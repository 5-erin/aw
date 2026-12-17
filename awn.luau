-- awn.luau, 09/09/2026
-- Bidirectional inference with semantic subtyping and normalization.

-- https://pnwamk.github.io/sst-tutorial/
-- https://rfcs.luau.org/local-type-inference.html
-- https://rfcs.luau.org/lower-bounds-calculation.html
-- https://luau.org/news/2022-10-31-luau-semantic-subtyping/
-- https://www.cduce.org/papers/gentle.pdf

local awn = {}

local caw = require("./caw")

local logInference = false
local typeErrors: { caw.Diagnostic } = {}

-- `*error*`.
type ErrorType = {
    read Kind: "error",
}

-- `unknown`.
type UnknownType = {
    read Kind: "unknown",
}

-- `never.`
type NeverType = {
    read Kind: "never",
}

-- "Unknown"  = Not yet determined.
-- "Negative" = Appears in covariant positions (`'a <: T`) only, take upper bound (`T`) when eliminating.
-- "Positive" = Appears in contravariant positions (`U <: 'a`) only, take lower bound (`U`) when eliminating.
-- "Mixed"    = Appears in both kinds of positions, generalize and union with lower bound.
type Polarity = "Unknown" | "Negative" | "Positive" | "Mixed"

-- `T <: 'a <: U`.
type FreeType = {
    read Kind: "Free",
    Id: number,
    UpperBound: Type,
    LowerBound: Type,
}

-- `T`.
type GenericType = {
    read Kind: "Generic",
    read Name: string?,
}

-- Types of the form `T<U>`, where they may have generics that need to be substituted,
-- or are type functions.
type TypeInstantiationType = {
    read Kind: "TypeInstantiation",
    read Subject:
        | {
            read Kind: "BuiltInTypeFunction",
            read Name: string,
          }
        | {
            read Kind: "TypeAlias",
            read Target: Type,
          },
    read Arguments: { read Type? },
}

-- `nil`, `boolean`, `number`, `string`, `list`, `function`.
type PrimitiveType = {
    read Kind: "Primitive",
    read Primitive: "Unit" | "nil" | "boolean" | "number" | "string" | "list" | "function"
}

-- `true`, `"hello"`.
type SingletonType = {
    read Kind: "Singleton",
    read Value: string | boolean,
}

-- `{ T }`.
type ListType = {
    read Kind: "List",
    read Read: Type,
    read Write: Type,
}

-- `<T>(T, U) -> V`.
type FunctionType = {
    read Kind: "Function",
    read Generics: { read Type? },
    read Parameters: { read Type? },
    read Variadic: Type,
    read Returns: Type,
}

-- `~T`.
type NegationType = {
    read Kind: "Negation",
    read Negated: Type,
}

-- `T | U`.
type UnionType = {
    read Kind: "Union",
    read Components: { read Type? },
}

-- `T & U`.
type IntersectionType = {
    read Kind: "Intersection",
    read Components: { read Type? },
}

type TypeData =
    | ErrorType
    | NeverType
    | UnknownType
    | FreeType
    | GenericType
    | TypeInstantiationType
    | PrimitiveType
    | SingletonType
    | ListType
    | FunctionType
    | NegationType
    | UnionType
    | IntersectionType

type TypeShared = { alias: string? }

export type Type = TypeData & TypeShared

type NormalizedBooleanType = {
    read hasTrue: boolean,
    read hasFalse: boolean
}

type NormalizedStringType = {
    -- If `true`, we start from `string` and `items` are an intersection of negations with us.
    -- If `false`, we start from `never` and `items` are a union of string singletons.
    read cofinite: boolean,
    read items: { read [string]: true? },
}

type NormalizedListItemType = {
    read read: NormalizedType,
    read write: NormalizedType,
}

type NormalizedListType = {
    -- If `true`, we start from `list` and `items` ~~are an intersection of negations with us~~ should be empty.
    -- If `false`, we start from `never` and `items` are a union of lists.
    read cofinite: boolean,
    read items: { read NormalizedListItemType? },
}

type NormalizedFunctionComponentType = {
    read generics: { read Type? },
    read parameters: { read NormalizedType? },
    read variadic: NormalizedType,
    read returns: NormalizedType,
}

-- Intersection of functions.
type NormalizedFunctionItemType = { read NormalizedFunctionComponentType? }

type NormalizedFunctionType = {
    -- If `true`, we start from `functions` and `items` ~~are an intersection of negations with us~~ should be empty.
    -- If `false`, `items` are a union of intersections of functions.
    read cofinite: boolean,
    read items: { read NormalizedFunctionItemType? },
}

export type NormalizedType = {
    alias: string?,
    read errors:   boolean,
    read units:    boolean,
    read nils:     boolean,
    read booleans: NormalizedBooleanType,
    read numbers:  boolean,
    read strings:  NormalizedStringType,
    read lists: NormalizedListType,
    read functions: NormalizedFunctionType,
    -- Union of generic/free/pending expansion types. Key is the type, value is what it is being intersected with
    -- (by default, `unknown`.)
    read pending: { read [Type]: NormalizedType? },
}

local function unreachable(x: never)
    error(`Unexpected branch with value '{ x }' ({ typeof(x) }), this is an internal error.`, 2)
end

local function log(message: string)
    if logInference then
        print(message)
    end
end

local function makeType(ty: TypeData): Type
    local t = ty :: Type
    -- `AliasName`.
    return t
end

local errorType = makeType{ Kind = "error" }
local neverType = makeType{ Kind = "never" }
local unknownType = makeType{ Kind = "unknown" }
local unitType = makeType{ Kind = "Primitive", Primitive = "Unit" }
local nilType = makeType{ Kind = "Primitive", Primitive = "nil" }
local booleanType = makeType{ Kind = "Primitive", Primitive = "boolean" }
local numberType = makeType{ Kind = "Primitive", Primitive = "number" }
local stringType = makeType{ Kind = "Primitive", Primitive = "string" }
local topListType = makeType{ Kind = "Primitive", Primitive = "list" }
local topFunctionType = makeType{ Kind = "Primitive", Primitive = "function" }

local freeTypeCounter = 0

local function freeType()
    freeTypeCounter += 1

    return makeType{
        Kind = "Free",
        Id = freeTypeCounter,
        UpperBound = unknownType,
        LowerBound = neverType,
    }
end

local function genericType(name: string?)
    return makeType{
        Kind = "Generic",
        Name = name,
    }
end

local function typeInstantiationType(subject, arguments: { read Type })
    return makeType{
        Kind = "TypeInstantiation",
        Subject = subject,
        Arguments = arguments,
    }
end

local function singletonType(value)
    return makeType{
        Kind = "Singleton",
        Value = value,
    }
end

local function listType(read: Type, write: Type)
    return makeType{
        Kind = "List",
        Read = read,
        Write = write,
    }
end

local function functionType(generics, parameters, variadic, returns)
    return makeType{
        Kind = "Function",
        Generics = generics,
        Parameters = parameters,
        Variadic = variadic,
        Returns = returns,
    }
end

local function negationType(negated: Type)
    return makeType{
        Kind = "Negation",
        Negated = negated,
    }
end

local function unionType(components: { read Type })
    assert(#components > 1)

    return makeType{
        Kind = "Union",
        Components = components,
    }
end

local function intersectionType(components: { read Type })
    assert(#components > 1)

    return makeType{
        Kind = "Intersection",
        Components = components,
    }
end

local function errorReport(message: string, span: caw.Span): Type
    table.insert(typeErrors, {
        message = message,
        span = span,
    })
    return errorType
end

local missingSpan: caw.Span = {
    start = { offset = 1, line = 1, lineBeginning = 1 },
    stop = { offset = 1, line = 1, lineBeginning = 1 }
}

local function makeUnion(a: Type, b: Type): Type
    return awn.simplify(makeType{
        Kind = "Union",
        Components = { a, b },
    })
end

local function makeIntersection(a: Type, b: Type): Type
    return awn.simplify(makeType{
        Kind = "Intersection",
        Components = { a, b },
    })
end

local function actualUpperBound_(fty: FreeType, seen: { [FreeType]: true? })
    if seen[fty] then
        return unknownType
    end
    seen[fty] = true

    if fty.UpperBound.Kind == "Free" then
        return actualUpperBound_(fty.UpperBound, seen)
    else
        return fty.UpperBound
    end
end

local function actualLowerBound_(fty: FreeType, seen: { [FreeType]: true? })
    if seen[fty] then
        return neverType
    end
    seen[fty] = true

    if fty.LowerBound.Kind == "Free" then
        return actualLowerBound_(fty.LowerBound, seen)
    else
        return fty.LowerBound
    end
end

local function actualUpperBound(fty: FreeType)
    return actualUpperBound_(fty, {})
end

local function actualLowerBound(fty: FreeType)
    return actualLowerBound_(fty, {})
end

local function tiebreak(a: Type, b: Type): Type
    if a.Kind == "Free" and b.Kind == "Free" then
        return if a.Id > b.Id then a else b
    elseif a.Kind ~= "Free" then
        return a
    else
        return b
    end
end

local function cleanBounds(ty: Type): Type
    if ty.Kind == "Free" then
        ty.UpperBound = actualUpperBound(ty)
        ty.LowerBound = actualLowerBound(ty)
    elseif ty.Kind == "List" then
        cleanBounds(ty.Read)
        cleanBounds(ty.Write)
    end

    return ty
end

local function removeType_(haystack: Type, needle: Type, seen: { [Type]: nil | true }): Type
    if seen[haystack] then
        return haystack
    end

    seen[haystack] = true
    haystack = cleanBounds(haystack)

    if haystack.Kind == "Free" then
        if haystack.UpperBound == needle and haystack.LowerBound == needle then
            log(`Tiebreaking { awn.typeToString(haystack) } and { awn.typeToString(needle) }`)
            return cleanBounds(tiebreak(haystack, needle))
        end

        haystack.UpperBound = removeType_(haystack.UpperBound, needle, seen)
        haystack.LowerBound = removeType_(haystack.LowerBound, needle, seen)

    elseif haystack.Kind == "Union" or haystack.Kind == "Intersection" then
        local identity = if haystack.Kind == "Union" then neverType else unknownType
        local newComponents: { Type } = {}

        -- TODO luau cast.
        for _, component in (haystack :: UnionType).Components do
            local new = if component == needle then identity else removeType_(component, needle, seen)
            table.insert(newComponents, cleanBounds(new))
        end

        return makeType{
            Kind = haystack.Kind :: "Union",
            Components = newComponents,
        }
    end

    return cleanBounds(haystack)
end

local function removeType(haystack, needle)
    return removeType_(haystack, needle, {})
end

local function normalizedNever(): NormalizedType
    return {
        errors = false,
        units = false,
        nils = false,
        booleans = { hasTrue = false, hasFalse = false },
        numbers = false,
        strings = { cofinite = false, items = {} },
        lists = { cofinite = false, items = {} },
        functions = { cofinite = false, items = {} },
        pending = {},
    }
end

local function normalizedUnknown(): NormalizedType
    return {
        errors = false,
        units = true,
        nils = true,
        booleans = { hasTrue = true, hasFalse = true },
        numbers = true,
        strings = { cofinite = true, items = {} },
        lists = { cofinite = true, items = {} },
        functions = { cofinite = true, items = {} },
        pending = {},
    }
end

local function isBooleanNever(b: NormalizedBooleanType)
    return b.hasTrue == false and b.hasFalse == false
end

local function isBooleanTop(b: NormalizedBooleanType)
    return b.hasTrue == true and b.hasFalse == true
end

local function isStringNever(s: NormalizedStringType)
    -- TODO luau cast.
    return not s.cofinite and next(s.items :: any) == nil
end

local function isStringTop(s: NormalizedStringType)
    -- TODO luau cast.
    return s.cofinite and next(s.items :: any) == nil
end

local function isListNever(l: NormalizedListType)
    return not l.cofinite and #l.items == 0
end

local function isListTop(l: NormalizedListType)
    return l.cofinite and #l.items == 0
end

local function isFunctionNever(f: NormalizedFunctionType)
    return not f.cofinite and #f.items == 0
end

local function isFunctionTop(f: NormalizedFunctionType)
    return f.cofinite and #f.items == 0
end

local function isNever(n: NormalizedType): boolean
    return not n.units
        and not n.nils
        and isBooleanNever(n.booleans)
        and not n.numbers
        and isStringNever(n.strings)
        and isListNever(n.lists)
        and isFunctionNever(n.functions)
        and next(n.pending :: any) == nil
end

local function isUnknown(n: NormalizedType): boolean
    -- Check for all tops.
    return n.units
        and n.nils
        and isBooleanTop(n.booleans)
        and n.numbers
        and isStringTop(n.strings)
        and isListTop(n.lists)
        and isFunctionTop(n.functions)
end

-- Some types do not support negation with the current normalization implementation (discrete a.k.a. non-top lists and functions).
-- The "pending" types (generics, type function instances, and free types), however, have no theoretical negation.
local function hasNonNegatables(n: NormalizedType): boolean
    return #n.lists.items > 0
        or #n.functions.items > 0
        -- TODO luau cast.
        or (next(n.pending :: any) ~= nil)
end

local function negate(n: NormalizedType): NormalizedType
    local errors = n.errors

    if hasNonNegatables(n) then
        errorReport(`Type has non-negatables, such as discrete (non-top) lists, functions, generics, type functions, or free types.`, missingSpan)
        errors = true
    end

    return {
        errors = errors,
        units = not n.units,
        nils = not n.nils,
        booleans = { hasTrue = not n.booleans.hasTrue, hasFalse = not n.booleans.hasFalse },
        numbers = not n.numbers,
        strings = { cofinite = not n.strings.cofinite, items = n.strings.items },
        lists = { cofinite = not n.lists.cofinite, items = {} },
        functions = { cofinite = not n.functions.cofinite, items = {} },
        pending = {},
    }
end

local function union(a: NormalizedType, b: NormalizedType): NormalizedType
    local errors = a.errors or b.errors
    local units = a.units or b.units
    local nils = a.nils or b.nils
    local numbers = a.numbers or b.numbers

    local booleans = {
        hasTrue = a.booleans.hasTrue or b.booleans.hasTrue,
        hasFalse = a.booleans.hasFalse or b.booleans.hasFalse
    }

    local strings = { cofinite = false, items = {} }

    do
        local aStrings = a.strings
        local bStrings = b.strings
        local aSingles = aStrings.items
        local bSingles = bStrings.items

        -- `"a" | "b"`
        if not aStrings.cofinite and not bStrings.cofinite then
            local singles: { [string]: true } = {}

            for s, _ in aSingles do
                singles[s] = true
            end

            for s, _ in bSingles do
                singles[s] = true
            end

            strings = { cofinite = false, items = singles }
        -- `"a" | (string & ~"b")` == `string & ~"b"`
        elseif aStrings.cofinite ~= bStrings.cofinite then
            local singles: { [string]: true } = {}
            local incl
            local excl

            if aStrings.cofinite then
                excl = aSingles
                incl = bSingles
            else
                excl = bSingles
                incl = aSingles
            end

            for s, _ in excl do
                if not incl[s] then
                    singles[s] = true
                end
            end

            strings = { cofinite = true, items = singles }
        -- `(string & ~"a" & ~"b") | (string & ~"a" & ~"c")
        else
            -- `~"a" | ~"a"` == `~("a" & "a")` == `~"a"`
            -- `~"a" | ~"b"` == `~("a" & "b") == `string` (recall our current top is `string`, not `unknown`.)
            local singles: { [string]: true? } = {}

            for s, _ in aSingles do
                if bSingles[s] then
                    singles[s] = true
                end
            end

            strings = { cofinite = true, items = singles }
        end
    end

    local lists = nil

    if a.lists.cofinite or b.lists.cofinite then
        lists = { cofinite = true, items = {} }
    else
        local items = table.clone(a.lists.items) :: { NormalizedListItemType? }

        for _, bi in b.lists.items do
            local redundant = false

            for ii, i in items do
                local r1 = awn.isListSubtypeOf(i, bi)
                local r2 = awn.isListSubtypeOf(bi, i)

                if r1.holds and #r1.requiredBoundsChanges == 0 then
                    items[ii] = bi
                    redundant = true
                elseif r2.holds and #r2.requiredBoundsChanges == 0 then
                    redundant = true
                    break
                end
            end

            if not redundant then
                table.insert(items, bi)
            end
        end

        lists = {
            cofinite = false,
            items = items,
        }
    end

    local functions = nil

    if a.functions.cofinite or b.functions.cofinite then
        functions = { cofinite = true, items = {} }
    else
        local aItems = a.functions.items
        local bItems = b.functions.items

        local items = table.create<<NormalizedFunctionItemType>>(#aItems + #bItems)
        -- TODO luau cast.
        table.move(aItems :: any, 1, #aItems, 1, items)

        for _, bf in bItems do
            local redundant = false

            for i, af in items do
                -- If `A <: B`, then `A | B = B`.
                if awn.isFunctionItemSubtypeOf(bf, af, b, a).holds then
                    redundant = true
                    break
                elseif awn.isFunctionItemSubtypeOf(af, bf, a, b).holds then
                    items[i] = bf
                    redundant = true
                    break
                end
            end

            if not redundant then
                table.insert(items, bf)
            end
        end

        functions = { cofinite = false, items = items }
    end

    local pending: { [Type]: NormalizedType } = {}

    for ty, intersect in a.pending do
        local otherIntersect = b.pending[ty]

        if otherIntersect then
            -- `(T & string) | (T & nil)`
            -- ... sub `T = string?` ...
            -- `(string? & string) | (string? & nil)`
            -- a.k.a. `(string) | (nil)` a.k.a. `string?`
            -- a.k.a. `string? & string?`

            -- Union the intersectors.
            pending[ty] = union(intersect, otherIntersect)
        else
            pending[ty] = intersect
        end
    end

    for ty, intersect in b.pending do
        if pending[ty] then
            continue
        end

        pending[ty] = intersect
    end

    return {
        errors = errors,
        units = units,
        nils = nils,
        booleans = booleans,
        numbers = numbers,
        strings = strings,
        lists = lists,
        functions = functions,
        pending = pending,
    }
end

local function intersect(a: NormalizedType, b: NormalizedType, inside: { [Type]: true? }?): NormalizedType
    local errors = a.errors or b.errors
    local units = a.units and b.units
    local nils = a.nils and b.nils
    local numbers = a.numbers and b.numbers

    local booleans = {
        hasTrue = a.booleans.hasTrue and b.booleans.hasTrue,
        hasFalse = a.booleans.hasFalse and b.booleans.hasFalse
    }

    local strings = { cofinite = false, items = {} }

    do
        local aStrings = a.strings
        local bStrings = b.strings
        local aSingles = aStrings.items
        local bSingles = bStrings.items

        -- ("hello" | "hi") & "hi"
        if not aStrings.cofinite and not bStrings.cofinite then
            local singles: { [string]: true? } = {}

            for s, _ in aSingles do
                if bSingles[s] then
                    singles[s] = true
                end
            end

            strings = { cofinite = false, items = singles }
        -- ~"hello" & "hi"
        elseif aStrings.cofinite and bStrings.cofinite then
            local singles: { [string]: true? } = {}

            for s, _ in aSingles do
                singles[s] = true
            end

            for s, _ in bSingles do
                singles[s] = true
            end

            strings = { cofinite = true, items = singles }
        -- "hi" & ~"hello"
        else
            local singles: { [string]: true? } = {}
            local incl
            local excl

            if aStrings.cofinite then
                excl = aSingles
                incl = bSingles
            else
                excl = bSingles
                incl = aSingles
            end

            for s, _ in incl do
                if not excl[s] then
                    singles[s] = true
                end
            end

            strings = { cofinite = false, items = singles }
        end
    end

    local lists = nil

    if a.lists.cofinite or b.lists.cofinite then
        lists = if a.lists.cofinite then b.lists else a.lists
    else
        local items: { NormalizedListItemType } = {}

        for _, al in a.lists.items do
            for _, bl in b.lists.items do
                table.insert(items, {
                    read = intersect(al.read, bl.read),
                    write = union(al.write, bl.write),
                })
            end
        end

        lists = {
            cofinite = false,
            items = items,
        }
    end

    local functions = nil

    if a.functions.cofinite or b.functions.cofinite then
        functions = if a.functions.cofinite then b.functions else a.functions
    else
        local items: { NormalizedFunctionItemType } = {}

        for _, af in a.functions.items do
            for _, bf in b.functions.items do
                local cs = table.create<<NormalizedFunctionComponentType>>(#bf + #af)
                table.move(bf :: any, 1, #bf, 1, cs)
                table.move(af :: any, 1, #af, #cs + 1, cs)
                table.insert(items, cs)
            end
        end

        functions = {
            cofinite = false,
            items = items,
        }
    end

    local pending: { [Type]: NormalizedType } = {}

    do
        for ty, intersectsWith in a.pending do
            local nowInside = inside or {}

            if nowInside[ty] then
                continue
            end
            nowInside[ty] = true

            local bTy = b.pending[ty]
            pending[ty] = intersect(intersectsWith, bTy or b)

            nowInside[ty] = nil
        end

        for ty, intersectsWith in b.pending do
            local nowInside = inside or {}

            if nowInside[ty] then
                --continue
            end
            nowInside[ty] = true

            local aTy = a.pending[ty]

            if pending[ty] then
                pending[ty] = intersect(pending[ty], aTy or a, nowInside)
            else
                pending[ty] = intersect(intersectsWith, aTy or a, nowInside)
            end

            nowInside[ty] = nil
        end
    end

    return {
        errors = errors,
        units = units,
        nils = nils,
        booleans = booleans,
        numbers = numbers,
        strings = strings,
        lists = lists,
        functions = functions,
        pending = pending,
    }
end

local function normalize_(ty: Type, inside: { [Type]: true? }): NormalizedType
    if inside[ty] then
        log(`!!!!!! Recursive normalization: { awn.typeToString(ty) }`)
        return normalize_(errorType, {})
    end
    inside[ty] = true

    -- Initial state is `never`.
    local errors = false
    local units = false
    local nils = false
    local booleans = { hasTrue = false, hasFalse = false }
    local numbers = false
    local strings = { cofinite = false, items = {} }
    local lists = { cofinite = false, items = {} }
    local functions = { cofinite = false, items = {} }
    local pending: { [Type]: NormalizedType } = {}

    if ty.Kind == "error" then
        errors = true

    elseif ty.Kind == "unknown" then
        units = true
        nils = true
        booleans.hasTrue = true
        booleans.hasFalse = true
        numbers = true
        strings.cofinite = true
        lists.cofinite = true
        functions = { cofinite = true, items = {} }

    elseif ty.Kind == "never" then
        -- Default state.

    elseif ty.Kind == "Free" or ty.Kind == "Generic" or ty.Kind == "TypeInstantiation" then
        pending[ty] = normalizedUnknown()

    elseif ty.Kind == "Primitive" then
        if ty.Primitive == "Unit" then
            units = true
        elseif ty.Primitive == "nil" then
            nils = true
        elseif ty.Primitive == "boolean" then
            booleans.hasTrue = true
            booleans.hasFalse = true
        elseif ty.Primitive  == "number" then
            numbers = true
        elseif ty.Primitive == "string" then
            strings.cofinite = true
        elseif ty.Primitive == "list" then
            lists = { cofinite = true, items = {} }
        elseif ty.Primitive == "function" then
            functions = { cofinite = true, items = {} }
        else
            unreachable(ty.Primitive)
        end
    elseif ty.Kind == "Singleton" then
        if typeof(ty.Value) == "boolean" then
            if ty.Value then
                booleans.hasTrue = true
            else
                booleans.hasFalse = true
            end
        elseif typeof(ty.Value) == "string" then
            strings.items[ty.Value] = true :: true -- TODO luau cast.
        else
            error(`Invalid singleton kind '{ typeof(ty.Value) }'.`)
        end
    elseif ty.Kind == "List" then
        lists = { cofinite = false, items = { { read = normalize_(ty.Read, inside), write = normalize_(ty.Write, inside) } } }

    elseif ty.Kind == "Function" then
        local params = table.create<<NormalizedType>>(#ty.Parameters)

        for i, param in ty.Parameters do
            params[i] = normalize_(param, inside)
        end

        functions = {
            cofinite = false,
            items = {
                {
                    {
                        generics = ty.Generics,
                        parameters = params,
                        variadic = normalize_(ty.Variadic, inside),
                        returns = normalize_(ty.Returns, inside),
                    },
                },
            }
        }
    else
        if ty.Kind ~= "Negation" and ty.Kind ~= "Union" and ty.Kind ~= "Intersection" then
            unreachable(ty.Kind)
        end
    end

    local n: NormalizedType = {
        errors = errors,
        units = units,
        nils = nils,
        booleans = booleans,
        numbers = numbers,
        strings = strings,
        lists = lists,
        functions = functions,
        pending = pending,
    }

    if ty.Kind == "Negation" then
        n = negate(normalize_(ty.Negated, inside))
    elseif ty.Kind == "Union" then
        for _, component in ty.Components do
            n = union(n, normalize_(component, inside))
        end
    elseif ty.Kind == "Intersection" then
        n = normalizedUnknown()

        for _, component in ty.Components do
            n = intersect(n, normalize_(component, inside))
        end
    end

    n.alias = ty.alias
    inside[ty] = nil

    return n
end

local function normalize(ty: Type): NormalizedType
    return normalize_(ty, {})
end

local allowSimplify = true

local function simplify(ty: Type)
    if allowSimplify then
        return awn.normalizationToType(normalize(ty))
    else
        return ty
    end
end

type RequiredBoundsChange =
    | {
          read Target: Type,
          read Kind: "Upper",
          read Upper: Type,
      }
    | {
          read Target: Type,
          read Kind: "Lower",
          read Lower: Type,
      }

type SubtypingVariance = "Covariant" | "Contravariant" | "Invariant"

type SubtypeSuccess = {
    read holds: true,
    read surpressed: nil,
    read failedPath: nil,
    -- Changes to free type bounds we need to make so that the relation holds.
    read requiredBoundsChanges: { read RequiredBoundsChange },
}

type SubtypeFailure = {
    read holds: false,
    read surpressed: boolean,

    read a: NormalizedType,
    read b: NormalizedType,
    read variance: SubtypingVariance,
    read failedPath: string,
}

type SubtypingResult = SubtypeSuccess | SubtypeFailure

local function subtypeSuccess(changes: { read RequiredBoundsChange }?, variance: SubtypingVariance?): SubtypingResult
    return {
        holds = true,
        variance = variance or "Covariant",
        requiredBoundsChanges = changes or {},
    }
end

-- TODO luau `surpressed` and `failed` being inferred as `unknown`?
local function subtypeFailure(surpressed: boolean, a: NormalizedType, b: NormalizedType, failed: string, variance: SubtypingVariance?): SubtypingResult
    return {
        holds = false,
        surpressed = surpressed,

        a = a,
        b = b,
        variance = variance or "Covariant",
        failedPath = failed
    }
end

local function appendPath(r: SubtypingResult, with: string, a: NormalizedType, b: NormalizedType): SubtypingResult
    assert(not r.holds)
    return {
        holds = false,
        surpressed = r.surpressed,

        a = a,
        b = b,
        variance = r.variance,
        failedPath = r.failedPath .. " " .. with,
    }
end

type SpeculativeBounds = { [Type]: { upper: Type, lower: Type }? }

local function checkBoundsConsistency_(changes: { read RequiredBoundsChange }, stored: SpeculativeBounds, inside: { [Type]: true? }): { Type }
    local erroneousSet: { [Type]: true? } = {}

    for _, change in changes do
        assert(change.Target.Kind == "Free")

        if inside[change.Target] then
            continue
        end

        local currently = stored[change.Target] or {
            upper = change.Target.UpperBound,
            lower = change.Target.LowerBound,
        }

        if change.Kind == "Upper" then
            currently.upper = makeIntersection(currently.upper, change.Upper)
        elseif change.Kind == "Lower" then
            currently.lower = makeUnion(currently.lower, change.Lower)
        else
            unreachable(change.Kind)
        end

        local consistencyResult = awn.isSubtypeOf(normalize(currently.lower), normalize(currently.upper))

        if consistencyResult.holds then
            inside[change.Target] = true
            local innerErroneous = checkBoundsConsistency_(consistencyResult.requiredBoundsChanges, stored, inside)
            inside[change.Target] = nil

            for _, ty in innerErroneous do
                erroneousSet[ty] = true
            end
        else
            -- NOTE: Stringification won't have the actual bounds.
            log(`!!! Free type bounds mismatch for '{ awn.typeToString(change.Target) }': { consistencyResult.failedPath } !!!`)
            erroneousSet[change.Target] = true
        end

        stored[change.Target] = currently
    end

    local erroneous = {}
    for failed, _ in erroneousSet do
        table.insert(erroneous, failed)
    end

    return erroneous
end

local function checkBoundsConsistency(changes)
    return checkBoundsConsistency_(changes, {}, {})
end

local function applyBoundsChanges_(changes: { read RequiredBoundsChange }, inside: { [Type]: true? }): { Type }
    local erroneousSet: { [Type]: true? } = {}

    for _, change in changes do
        local target = change.Target
        assert(target.Kind == "Free")

        if inside[target] then
            continue
        end

        if change.Kind == "Upper" then
            target.UpperBound = makeIntersection(target.UpperBound, change.Upper)
        elseif change.Kind == "Lower" then
            target.LowerBound = makeUnion(target.LowerBound, change.Lower)
        else
            unreachable(change.Kind)
        end

        local consistencyResult = awn.isSubtypeOf(normalize(target.LowerBound), normalize(target.UpperBound))

        if consistencyResult.holds then
            inside[target] = true
            local innerErroneous = applyBoundsChanges_(consistencyResult.requiredBoundsChanges, inside)
            inside[target] = nil

            for _, ty in innerErroneous do
                erroneousSet[ty] = true
            end
        else
            log(`Free type bounds mismatch for '{ awn.typeToString(target) }': { consistencyResult.failedPath }`)
            erroneousSet[target] = true
        end
    end

    local erroneous = {}
    for failed, _ in erroneousSet do
        table.insert(erroneous, failed)
    end

    return erroneous
end

local function applyBoundsChanges(changes)
    return applyBoundsChanges_(changes, {})
end

local function normalizationToString(n: NormalizedType, opts: { read DoNotTryNegating: boolean? }?): string
    return awn.typeToString(awn.normalizationToType(n), { DoNotTryNegating = if opts then opts.DoNotTryNegating else false })
end

local function normalizedFunctionComponentToString(nfc: NormalizedFunctionComponentType): string
    local gensStrings = table.create<<string>>(#nfc.generics)
    local paramStrings = table.create<<string>>(#nfc.parameters + 1)

    for i, gen in nfc.generics do
        gensStrings[i] = awn.typeToString(gen)
    end

    for i, param in nfc.parameters do
        paramStrings[i] = normalizationToString(param)
    end

    if not isNever(nfc.variadic) then
        paramStrings[#nfc.parameters + 1] = `...{ normalizationToString(nfc.variadic) }`
    end

    local str = `({ table.concat(paramStrings, ", ") }) -> { if nfc.returns then normalizationToString(nfc.returns) else "()" }`

    if #nfc.generics > 0 then
        str = `<{ table.concat(gensStrings, ", ") }>` .. str
    end

    return str
end

local function normalizedFunctionComponentToFunctionType(nfc: NormalizedFunctionComponentType): Type
    local parameters = table.create<<Type>>(#nfc.parameters)

    for i, param in nfc.parameters do
        parameters[i] = awn.normalizationToType(param)
    end

    return functionType(
        nfc.generics,
        parameters,
        awn.normalizationToType(nfc.variadic),
        awn.normalizationToType(nfc.returns)
    )
end

local function isListSubtypeOf(a: NormalizedListItemType, b: NormalizedListItemType): SubtypingResult
    local r1 = awn.isSubtypeOf(a.read, b.read)
    if not r1.holds then
        return appendPath(r1, "when reading", a.read, b.read)
    end

    local r2 = awn.isSupertypeOf(a.write, b.write)
    if not r2.holds then
        return appendPath(r2, "when writing", a.write, b.write)
    end

    local changes: { RequiredBoundsChange } = {}
    table.move(r1.requiredBoundsChanges, 1, #r1.requiredBoundsChanges, 1, changes)
    table.move(r2.requiredBoundsChanges, 1, #r2.requiredBoundsChanges, #changes + 1, changes)

    return {
        holds = true,
        requiredBoundsChanges = changes,
    }
end

function awn.isFunctionItemSubtypeOf(a: NormalizedFunctionItemType, b: NormalizedFunctionItemType, nA: NormalizedType, nB: NormalizedType): SubtypingResult
    local requiredChanges = {}
    -- print("\n-----\n")

    for i, cb in b do
        type AbsorptionRecord = {
            read overload: NormalizedFunctionComponentType,
            read remaining: { NormalizedType? },
        }

        local paramAbsorption: { AbsorptionRecord? } = {}
        local found = false
        local failed = {}

        for ica, ca in a do
            local signature = if #a > 1 then `'{ normalizedFunctionComponentToString(ca) }'` else "It"

            if #ca.parameters ~= #cb.parameters and isNever(ca.variadic) then
                table.insert(failed, `'{ signature }' has a differing number of parameters.`)
                continue
            end

            local paramsMatched = true
            local instantiate = #ca.generics > 0
            local nonInstantiated = normalizedFunctionComponentToString(ca)
            local instantiationFailed = false

            if instantiate then
                local aFn = normalizedFunctionComponentToFunctionType(ca)
                local bFn = normalizedFunctionComponentToFunctionType(cb)
                local instantiation = awn.instantiateGenericsAtCallsite(aFn, bFn, false)
                assert(instantiation.bounds)

                for _, free in instantiation.erroneous do
                    local gen = instantiation.freeTypeToGeneric[free]
                    local bound = instantiation.bounds[free]
                    assert(bound)
                    assert(free.Kind == "Free")

                    if gen then
                        table.insert(
                            failed,
                            `'{ awn.typeToString(gen) }' would have to be '{ awn.typeToString(bound.upper) }'`
                                .. ` while being called with '{ awn.typeToString(bound.lower) }'.`
                        )
                    else
                        table.insert(
                            failed,
                            `Provided '{ awn.typeToString(bound.lower) }' where '{ awn.typeToString(bound.upper) }'`
                                .. ` was expected.`
                        )
                    end

                    instantiationFailed = true
                end

                local instantiatedNorm = normalize(instantiation.result)
                assert(not instantiatedNorm.functions.cofinite)

                local f = instantiatedNorm.functions.items[1]
                assert(f)

                ca = assert(f[1])
                signature = `'{ normalizedFunctionComponentToString(ca) }' (instantiation of '{ nonInstantiated }')`
            end

            if instantiationFailed then
                continue
            end

            local thisAbsorption = nil

            -- TODO.
            for _, absorbs in paramAbsorption do
                local ok = true

                for i, receiving in cb.parameters do
                    if i == #cb.parameters then
                        continue
                    end

                    local allowing = ca.parameters[i] or ca.variadic

                    if hasNonNegatables(allowing) then
                        ok = false
                        break
                    end

                    local abs = assert(absorbs.overload.parameters[i])
                    assert(abs)

                    --[[
                        f: ((true, true) -> number) & ((false, false) -> number)
                        <: (boolean, boolean) -> number

                        In the first overload, we visit `(true, true) -> number` with `(boolean, boolean) -> number`,
                        `(true, false)`, `(false, true)`, and `(false, false)` should remain.
                        The second overload absorbs `(false, false)`, leaving `(true, false)` and `(false, true)`.

                        Set 1: `(true, boolean & ~true)`, `(boolean & ~true, true)`, `(boolean & ~true, boolean & ~true)`.
                        Set 2: `(true, boolean & ~true)`, `(boolean & ~true, true)`, `(boolean & ~true & ~false, boolean & ~true & ~false)` (aka `never` aka fully absorbed)
                    ]]--

                    -- print(`ABS: { normalizationToString(abs) } & ~{ normalizationToString(allowing) } = { normalizationToString(intersect(abs, negate(allowing))) }`)

                    -- print(`AAA { normalizationToString(allowing) } and { normalizationToString(abs) }`)
                    if not awn.isSubtypeOf(allowing, abs).holds then
                        ok = false
                        break
                    end
                end

                if ok then
                    thisAbsorption = absorbs
                    break
                end
            end

            -- print(signature)
            if not thisAbsorption then
                thisAbsorption = { overload = ca, remaining = {} :: { NormalizedType? } }
                -- print("Here")
                table.insert(paramAbsorption, thisAbsorption)
            end

            assert(thisAbsorption)

            for i, receiving in cb.parameters do
                local allowing = ca.parameters[i] or ca.variadic
                local paramResult = awn.isSupertypeOf(allowing, receiving)

                if paramResult.holds then
                    -- TODO luau cast.
                    table.move(paramResult.requiredBoundsChanges, 1, #paramResult.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
                    thisAbsorption.remaining[i] = normalizedNever()
                else
                    if hasNonNegatables(allowing) or isNever(intersect(receiving, allowing)) then
                        local paramStr = normalizationToString(assert(cb.parameters[i]))
                        table.insert(
                            failed,
                            `{ signature } does not accept argument #{ i } '{ paramStr }': { paramResult.failedPath }`
                        )

                        paramsMatched = false
                    else
                        --[[
                            For example:

                            ---
                            let f: (true -> number) & (false -> string) = valuenever
                            let x: boolean | nil = true
                            let y = f(x)
                            ---

                            By function call, we have the subtype constraint `(true -> number) & (false -> string) <: (boolean | nil) -> 'a`.
                            `receiving` is `boolean | nil`, `allowing` is `true` for overload #1 and `false` for overload #2.

                            * The first overload consumes/"absorbs" `true` from `boolean | nil`, `false | nil` remain
                                (`(boolean | nil) & ~true` = `false | nil`).
                            * The second overload absorbs `false`, so `(false | nil) & ~false` = `nil`, `nil` remains.
                            * There are no remaining overloads to consume the argument down to `never`, so we report an error when this loop exits.
                            * If the `| nil` was omitted, then we would've consumed the entirety of the argument.
                                The inferred return type would then be `number | string` as `receiving & allowing` is inhabited for both overloads.
                        ]]--
                        local missing = intersect(thisAbsorption.remaining[i] or receiving, negate(allowing))
                        -- print(`{ i }: { normalizationToString(thisAbsorption.remaining[i] or receiving) } & ~{ normalizationToString(allowing) } = { normalizationToString(missing) }`)
                        thisAbsorption.remaining[i] = missing
                    end
                end
            end

            if #cb.parameters < #ca.parameters then
                table.insert(failed, `{ signature } expects at least { #ca.parameters } argument(s), but might receive { #cb.parameters }`)
                paramsMatched = false
            end

            local variadicResult = awn.isSupertypeOf(ca.variadic, cb.variadic)

            if variadicResult.holds then
                -- TODO luau cast.
                table.move(variadicResult.requiredBoundsChanges, 1, #variadicResult.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
            else
                local paramStr = normalizationToString(cb.variadic)
                table.insert(
                    failed,
                    `{ signature } does not accept variadics '...{ paramStr }': { variadicResult.failedPath }`
                )

                paramsMatched = false
            end

            if not paramsMatched then
                continue
            end

            if ca.returns and cb.returns then
                local returnResult = awn.isSubtypeOf(ca.returns, cb.returns)

                if returnResult.holds then
                    -- TODO luau cast.
                    table.move(returnResult.requiredBoundsChanges, 1, #returnResult.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
                else
                    table.insert(
                        failed,
                        `{ signature } does not return '{ normalizationToString(cb.returns) }': { returnResult.failedPath }`
                    )
                    continue
                end
            end

            found = true
        end

        for _, a in paramAbsorption do
            for i, p in a.remaining do
                if not isNever(p) then
                    table.insert(failed, `Function does not accept '{ normalizationToString(p) }' for argument #{ i }.`)
                    found = false
                end
            end
        end

        if not found then
            local paramStrings = table.create<<string>>(#cb.parameters)

            for i, param in cb.parameters do
                paramStrings[i] = normalizationToString(param)
            end

            local signature = `({ table.concat(paramStrings, ", ") }) -> { if cb.returns then normalizationToString(cb.returns) else "()" }`

            if #b > 1 then
                return subtypeFailure(false, nA, nB, `No compatible overload was found for #{ i } '{ signature }':\n* { table.concat(failed, "\n* ") }`)
            else
                return subtypeFailure(false, nA, nB, `\n* { table.concat(failed, "\n* ") }`)
            end
        end
    end

    return subtypeSuccess(requiredChanges)
end

local function normalizedFunctionItemToNormalizedType(f: NormalizedFunctionItemType): NormalizedType
    return {
        errors = false,
        units = false,
        nils = false,
        booleans = { hasTrue = false, hasFalse = false },
        numbers = false,
        strings = { cofinite = false, items = {} },
        lists = { cofinite = false, items = {} },
        functions = { cofinite = false, items = { f } },
        pending = {},
    }
end

function awn.isFunctionSubtypeOf(a: NormalizedFunctionType, b: NormalizedFunctionType, nA: NormalizedType, nB: NormalizedType): SubtypingResult
    -- `((A) -> B) & ((C) -> D) & ... <: function`
    if not a.cofinite and b.cofinite then
        return subtypeSuccess()
    end

    if a.cofinite and not b.cofinite then
        return subtypeFailure(false, nA, nB, "Unexpected `function`.")
    end

    if a.cofinite and b.cofinite then
        return subtypeSuccess()
    end

    local requiredChanges = {}

    for _, af in a.items do
        local an = normalizedFunctionItemToNormalizedType(af)
        local ok = false
        local failed

        for _, bf in b.items do
            local bn = normalizedFunctionItemToNormalizedType(bf)
            local r = awn.isFunctionItemSubtypeOf(af, bf, an, bn)

            if r.holds then
                ok = true
                table.move(r.requiredBoundsChanges :: any, 1, #r.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)

                break
            end

            failed = r
        end

        if not ok then
            if failed then
                return failed
            else
                return subtypeFailure(false, an, nB, "Incompatible function.")
            end
        end
    end

    return subtypeSuccess(requiredChanges)
end

local function freeTypesOf(n: NormalizedType): { Type }?
    local frees = {}

    for ty, _ in n.pending do
        if ty.Kind == "Free" then
            table.insert(frees, ty)
        end
    end

    if #frees > 0 then
        return frees
    else
        return nil
    end
end

--[[
local function concretePortionOf(n: NormalizedType): NormalizedType
    return {
        errors = n.errors,
        units = n.units,
        nils = n.nils,
        booleans = n.booleans,
        numbers = n.numbers,
        strings = n.strings,
        lists = n.lists,
        functions = n.functions,
        pending = {},
    }
end
]]--

local function isSubtypeOf(a: NormalizedType, b: NormalizedType): SubtypingResult
    local requiredChanges: { RequiredBoundsChange } = {}

    local aFrees = freeTypesOf(a)
    if aFrees then
        -- TODO luau removing annotation causes read-write indexer mismatch error
        -- local rem = negate(concretePortionOf(a))

        for _, free in aFrees do
            -- TODO luau doesn't typecheck without required annotation.
            local rbc: RequiredBoundsChange = {
                Target = free,
                Kind = "Upper",
                Upper = awn.normalizationToType(b),
                -- IntersectUpperWith = awn.normalizationToType(intersect(b, rem)),
            }
            table.insert(requiredChanges, rbc)
        end
    end

    local bFrees = freeTypesOf(b)
    if bFrees then
        for _, free in bFrees do
            -- TODO luau doesn't typecheck without explicit annotation.
            local rbc: RequiredBoundsChange = {
                Target = free,
                Kind = "Lower",
                Lower = awn.normalizationToType(a),
            }
            table.insert(requiredChanges, rbc)
        end
    end

    if #requiredChanges > 0 then
        return subtypeSuccess(requiredChanges)
    end

    local surpressed = a.errors or b.errors

    local function fail(reason)
        return subtypeFailure(surpressed, a, b, reason)
    end

    if a.units and not b.units then
        return fail("Unexpected `()`")
    end

    if a.nils and not b.nils then
        return fail("Unexpected `nil`")
    end

    if a.booleans.hasTrue and not b.booleans.hasTrue then
        return fail("Unexpected `true`")

    elseif a.booleans.hasFalse and not b.booleans.hasFalse then
        return fail("Unexpected `false`")
    end

    if a.numbers and not b.numbers then
        return fail("Unexpected `number`")
    end

    -- `string </: "a" | "b" | ...`
    if a.strings.cofinite and not b.strings.cofinite then
        return fail("Unexpected `string`")

    elseif not a.strings.cofinite and b.strings.cofinite then
        for s, _ in a.strings.items do
            if b.strings.items[s] then
                return fail(`\`"{ s }"\` was excluded`)
            end
        end
    elseif a.strings.cofinite and b.strings.cofinite then
        for s, _ in b.strings.items do
            if not a.strings.items[s] then
                return fail(`Missing negation of \`"{ s }"\``)
            end
        end
    elseif not a.strings.cofinite and not b.strings.cofinite then
        for s, _ in a.strings.items do
            if not b.strings.items[s] then
                return fail(`Unexpected \`"{ s }"\``)
            end
        end
    end

    -- `list </: { T }`
    if a.lists.cofinite and not b.lists.cofinite then
        return fail("Unexpected `list`")
    elseif not a.lists.cofinite and b.lists.cofinite then
        -- TODO.
        -- if isListSubtypeOf(a.lists, b.lists).holds then
        --     return subtypeFailure(surpressed, "List was excluded")
        -- end

    elseif a.lists.cofinite and b.lists.cofinite then
        -- TODO.

    elseif not a.lists.cofinite and not b.lists.cofinite then
        for _, al in a.lists.items do
            local ok = false
            local failed

            for _, bl in b.lists.items do
                local r = isListSubtypeOf(al, bl)

                if r.holds then
                    table.move(r.requiredBoundsChanges :: any, 1, #r.requiredBoundsChanges, #requiredChanges + 1, requiredChanges)
                    ok = true
                    break
                end

                failed = r
            end

            if not ok then
                if failed then
                    return appendPath(failed, "in list items", a, b)
                else
                    return fail(`List not allowed`)
                end
            end
        end
    end

    local fr = awn.isFunctionSubtypeOf(a.functions, b.functions, a, b)

    if fr.holds then
        table.move(fr.requiredBoundsChanges :: any, 1, #fr.requiredBoundsChanges, #requiredChanges + 1, requiredChanges)
    else
        return fr
    end

    for ty, upperBound in a.pending do
        local otherBound = b.pending[ty]
        local upperBoundResult

        if otherBound then
            upperBoundResult = isSubtypeOf(upperBound, otherBound)
        else
            upperBoundResult = isSubtypeOf(upperBound, b)
        end

        if not upperBoundResult.holds then
            return fail(`Unexpected \`{ awn.typeToString(ty) }{ if isUnknown(upperBound) then "" else " & " .. normalizationToString(upperBound) }\``)
        end
    end

    return subtypeSuccess(requiredChanges)
end

local function isSupertypeOf(a: NormalizedType, b: NormalizedType): SubtypingResult
    local result = isSubtypeOf(b, a)
    -- result.Variance = "Contravariant"

    return result
end

local function isExactly(a: NormalizedType, b: NormalizedType): SubtypingResult
    local r1 = isSubtypeOf(a, b)

    if not r1.holds then
        return r1
    end

    local r2 = isSubtypeOf(b, a)

    if not r2.holds then
        return r2
    end

    local boundsChanges = {}
    -- TODO luau cast.
    table.move(r1.requiredBoundsChanges :: any, 1, #r1.requiredBoundsChanges, 1, boundsChanges)
    table.move(r2.requiredBoundsChanges :: any, 1, #r2.requiredBoundsChanges, #boundsChanges + 1, boundsChanges)

    return {
        holds = true,
        requiredBoundsChanges = boundsChanges,
    }
end

type ToStringOptions = {
    read Alias: string?,
    read HideFreeTypeBounds: boolean?,
    read DoNotTryNegating: boolean?,
}

type ToStringState = {
    options: ToStringOptions,
    assignedNames: { [Type]: string? },
    names: { [string]: true? },
    genericNameCount: number,
    freeNameCount: number,
    recursiveTypeCount: number,
    inside: { [Type]: true? },
    recursive: { [Type]: string? },
    currentlyRecursing: Type?,
    freeTypeDepth: number,
    indent: string,
    wantParens: boolean,
}

local function typeToString_(ty: Type, state: ToStringState): string
    local opts = state.options

    if state.currentlyRecursing ~= ty then
        local rec = state.recursive[ty]
        if rec then
            return rec
        end

        if state.inside[ty] then
            state.recursiveTypeCount += 1

            local name = ty.alias or `t{ state.recursiveTypeCount }`
            state.recursive[ty] = name

            return name
        end
    end

    state.currentlyRecursing = nil
    state.inside[ty] = true
    local str

    local function genericTypeName(tyvar: Type)
        assert(tyvar.Kind == "Generic")
        local already = tyvar.Name or state.assignedNames[tyvar]

        if already then
            return already
        else
            local name = string.char((state.genericNameCount + 19) % 26 + 65)

            if state.genericNameCount > 25 then
                name ..= state.genericNameCount // 25 + 1
            end

            while state.names[name] do
                state.genericNameCount += 1
                name = string.char((state.genericNameCount + 19) % 26 + 65)

                if state.genericNameCount > 25 then
                    name ..= state.genericNameCount // 25 + 1
                end
            end

            state.assignedNames[tyvar] = name
            state.names[name] = true
            state.genericNameCount += 1

            return name
        end
    end

    local function freeTypeName(tyvar: Type)
        assert(tyvar.Kind == "Free")
        local already = state.assignedNames[tyvar]

        if already then
            return already
        else
            local name = `'{ string.char(state.freeNameCount % 26 + 97) }`

            if state.freeNameCount > 25 then
                name ..= state.freeNameCount // 25 + 1
            end

            while state.names[name] do
                state.freeNameCount += 1
                name = `'{ string.char(state.freeNameCount % 26 + 97) }`

                if state.freeNameCount > 25 then
                    name ..= state.freeNameCount // 25 + 1
                end
            end

            state.assignedNames[tyvar] = name
            state.names[name] = true
            state.freeNameCount += 1

            return name
        end
    end

    if ty.alias and ty.alias ~= opts.Alias then
        str = ty.alias
    elseif ty.Kind == "error" then
        str = "*error*"
    elseif ty.Kind == "never" then
        str = "never"
    elseif ty.Kind == "unknown" then
        str = "unknown"
    elseif ty.Kind == "Primitive" then
        if ty.Primitive == "Unit" then
            str = "()"
        else
            str = ty.Primitive
        end
    elseif ty.Kind == "List" then
        local wantedParens = state.wantParens
        state.wantParens = false

        local readNorm = normalize(ty.Read)
        local writeNorm = normalize(ty.Write)
        local r = isExactly(readNorm, writeNorm)

        if ty.Read == ty.Write or (r.holds and #r.requiredBoundsChanges == 0) then
            str = `\{ { typeToString_(ty.Read, state) } }`
        else
            if isUnknown(readNorm) then
                str = `\{ write { typeToString_(ty.Write, state) } }`
            elseif isNever(writeNorm) then
                str = `\{ read { typeToString_(ty.Read, state) } }`
            else
                str = `\{ read { typeToString_(ty.Read, state) }, write { typeToString_(ty.Write, state) } }`
            end
        end

        state.wantParens = wantedParens

    elseif ty.Kind == "Singleton" then
        if typeof(ty.Value) == "string" then
            str = `"{ ty.Value }"`
        else
            str = tostring(ty.Value)
        end
    elseif ty.Kind == "Generic" then
        str = genericTypeName(ty)
    elseif ty.Kind == "Function" then
        str = ""

        local wantedParens = state.wantParens
        state.wantParens = false

        if #ty.Generics > 0 then
            local gens = table.create<<string>>(#ty.Generics)

            for i, gen in ty.Generics do
                gens[i] = typeToString_(gen, state)

                assert(gen.Kind == "Generic")
                if gen.Name then
                    state.names[gen.Name] = true
                end
            end

            str = `<{ table.concat(gens, ", ") }>`
        end

        local params = table.create<<string>>(#ty.Parameters + 1)

        for i, param in ty.Parameters do
            params[i] = typeToString_(param, state)
        end

        if ty.Variadic.Kind ~= "never" then
            table.insert(params, `...{ typeToString_(ty.Variadic, state) }`)
        end

        if #ty.Parameters == 1 and #ty.Generics == 0 and ty.Variadic.Kind == "never" then
            state.wantParens = true
            str ..= `{ typeToString_(assert(ty.Parameters[1]), state) } -> `
            state.wantParens = false
        else
            str ..= `({ table.concat(params, ", ") }) -> `
        end

        str ..= typeToString_(ty.Returns, state)

        state.wantParens = wantedParens

        if wantedParens then
            str = `({ str })`
        end

    elseif ty.Kind == "TypeInstantiation" then
        local subject = ""

        if ty.Subject.Kind == "BuiltInTypeFunction" then
            subject = ty.Subject.Name

        elseif ty.Subject.Kind == "TypeAlias" then
            local wantedParens = state.wantParens
            state.wantParens = true

            subject = ty.Subject.Target.alias or typeToString_(ty.Subject.Target, state)

            state.wantParens = wantedParens
        else
            unreachable(ty.Subject.Kind)
        end

        local arguments = table.create<<string>>(#ty.Arguments)

        for i, a in ty.Arguments do
            arguments[i] = typeToString_(a, state)
        end

        str = `{ subject }<{ table.concat(arguments, ", ") }>`

    elseif ty.Kind == "Negation" then
        local wantedParens = state.wantParens
        state.wantParens = true

        local inner = typeToString_(ty.Negated, state)
        str = `~{ inner }`

        state.wantParens = wantedParens

    elseif ty.Kind == "Union" or ty.Kind == "Intersection" then
        str = ""

        local sep = if ty.Kind == "Union" then "|" else "&"
        -- local prevdent = state.indent
        -- state.indent ..= "    "

        local wantedParens = state.wantParens
        state.wantParens = true

        if wantedParens then
            str = "(" --.. prevdent
        end

        -- TODO luau cast.
        for i, c in (ty :: UnionType).Components do
            local ts = typeToString_(c, state)
            -- str ..= `\n{ state.indent } { sep } { ts }`

            if i == 1 then
                str ..= ts
            else
                str ..= ` { sep } { ts }`
            end
        end

        if wantedParens then
            str ..= ")" --"\n" .. prevdent .. ")\n"
        end

        -- state.indent = prevdent
        state.wantParens = wantedParens

    elseif ty.Kind == "Free" then
        str = freeTypeName(ty)
        str = string.rep("'", state.freeTypeDepth) .. str

        if not opts.HideFreeTypeBounds then
            local showedBounds = false
            state.freeTypeDepth += 1

            if ty.UpperBound.Kind ~= "unknown" then
                str ..= ` <: { typeToString_(ty.UpperBound, state) }`
                showedBounds = true
            end

            if ty.LowerBound.Kind ~= "never" then
                str = `{ typeToString_(ty.LowerBound, state) } <: ` .. str
                showedBounds = true
            end

            if showedBounds then
                str = `({ str })`
            end

            state.freeTypeDepth -= 1
        end
    else
        unreachable(ty.Kind)
        error(`Unreachable.`)
    end

    state.inside[ty] = nil
    return str
end

local loggingAssignedNames = {}

local function typeToString_inner(ty, tsopts: ToStringOptions?)
    local opts: ToStringOptions = tsopts or {}
    local state: ToStringState = {
        options = opts,
        assignedNames = if logInference then loggingAssignedNames else {},
        names = {},
        recursiveTypeCount = 0,
        genericNameCount = 0,
        freeNameCount = 0,
        inside = {},
        recursive = {},
        currentlyRecursing = nil,
        freeTypeDepth = 0,
        indent = "",
        wantParens = false,
    }

    for _, name in state.assignedNames do
        state.names[name] = true
    end

    typeToString_(ty, state)
    local str = typeToString_(ty, state)

    if next(state.recursive) ~= nil then
        state.recursiveTypeCount = -math.huge
        local onNewlines = false
        local wheres = {}

        for ty, name in state.recursive do
            state.currentlyRecursing = ty
            local where = typeToString_(ty, state)

            if #where > 32 then
                onNewlines = true
            end

            table.insert(wheres, `where { name } = { where }`)
        end

        if onNewlines then
            str ..= `\n{ table.concat(wheres, "\n") }`
        else
            str ..= " " .. table.concat(wheres, "\n")
        end
    end

    return str
end

local tryNegationInStringification = true

local function typeToString(ty, tsopts: ToStringOptions?)
    local normalString = typeToString_inner(ty, tsopts)

    if tryNegationInStringification and (not tsopts or not tsopts.DoNotTryNegating) then
        local norm = normalize(ty)
        if not isUnknown(norm) and not hasNonNegatables(norm) then
            local negated = negate(norm)

            local normToType = awn.normalizationToType(negated)
            local negatedString = typeToString(negationType(normToType), { DoNotTryNegating = true })

            if #negatedString < #normalString then
                return negatedString
            end
        end
    end

    return normalString
end

-- TODO luau This should infer as having a `read` indexer.
local function keysOf<K>(t: { read [K]: unknown }): { K }
    local keys = {}

    for k, _ in t do
        table.insert(keys, k)
    end

    return keys
end

local function normalizationToType(n: NormalizedType): Type
    local t: { Type } = {}

    if n.errors then
        table.insert(t, errorType)
    end

    if isUnknown(n) then
        table.insert(t, unknownType)
    else
        if n.units then
            table.insert(t, unitType)
        end

        if n.nils then
            table.insert(t, nilType)
        end

        if n.booleans.hasTrue and n.booleans.hasFalse then
            table.insert(t, booleanType)
        elseif n.booleans.hasTrue then
            table.insert(t, singletonType(true))
        elseif n.booleans.hasFalse then
            table.insert(t, singletonType(false))
        end

        if n.numbers then
            table.insert(t, numberType)
        end

        if isStringTop(n.strings) then
            table.insert(t, stringType)
        elseif not isStringNever(n.strings) then
            local strs: { Type } = {}
            local singles = keysOf(n.strings.items)
            table.sort(singles)

            for _, s in singles do
                local sty = singletonType(s)

                if n.strings.cofinite then
                    table.insert(strs, negationType(sty))
                else
                    table.insert(strs, sty)
                end
            end

            if n.strings.cofinite then
                table.insert(strs, 1, stringType)
                table.insert(t, intersectionType(strs))
            else
                if #strs == 1 then
                    table.insert(t, strs[1])
                else
                    table.insert(t, unionType(strs))
                end
            end
        end

        if n.lists.cofinite then
            table.insert(t, topListType)
        else
            local l = table.create<<Type>>(#n.lists.items)

            for i, li in n.lists.items do
                l[i] = listType(normalizationToType(li.read), normalizationToType(li.write))
            end

            if #l > 1 then
                table.insert(t, unionType(l))
            elseif #l == 1 then
                table.insert(t, l[1])
            end
        end

        if n.functions.cofinite then
            assert(#n.functions.items == 0)
            table.insert(t, topFunctionType)
        else
            local fs = table.create<<Type>>(#n.functions.items)

            for i, f in n.functions.items do
                local cs = table.create<<Type>>(#f)
                assert(#f > 0)

                for ic, c in f do
                    local params = table.create<<Type>>(#c.parameters)

                    for i, param in c.parameters do
                        params[i] = normalizationToType(param)
                    end

                    cs[ic] = functionType(c.generics, params, normalizationToType(c.variadic), normalizationToType(c.returns))
                end

                if #cs == 1 then
                    fs[i] = cs[1]
                else
                    fs[i] = intersectionType(cs)
                end
            end

            if #fs == 1 then
                table.insert(t, fs[1])
            elseif #fs > 1 then
                table.insert(t, unionType(fs))
            end
        end

        if next(n.pending :: any) ~= nil then
            local pends = {}
            local already = {}
            local pendsOrdered = keysOf(n.pending)

            table.sort(pendsOrdered, function(a: Type, b: Type)
                local as = ""
                local bs = ""

                if a.Kind == "Generic" then
                    as = a.Name or ""
                elseif a.Kind == "Free" then
                    as = a.Id
                end

                if b.Kind == "Generic" then
                    bs = b.Name or ""
                elseif b.Kind == "Free" then
                    bs = b.Id
                end

                if typeof(as) == typeof(bs) then
                    -- TODO luau cast.
                    return as < bs :: any
                else
                    if already[bs] then
                        return true
                    else
                        already[bs] = true
                        return false
                    end
                end
            end)

            for _, ty in pendsOrdered do
                local inter = assert(n.pending[ty])

                if isUnknown(inter) then
                    table.insert(pends, ty)
                else
                    table.insert(pends, intersectionType({ ty, normalizationToType(inter) }))
                end
            end

            if #pends == 1 then
                table.insert(t, pends[1])
            elseif #pends > 1 then
                table.insert(t, unionType(pends))
            end
        end
    end

    if #t == 0 then
        assert(isNever(n))

        local ty = table.clone(neverType)
        ty.alias = n.alias

        return ty

    elseif #t == 1 then
        local ty = t[1]

        if ty.Kind ~= "Primitive" and ty.Kind ~= "never" and ty.Kind ~= "unknown" and ty.Kind ~= "Generic" and ty.Kind ~= "Free" then
            ty = table.clone(ty)
            ty.alias = n.alias
        end

        return ty
    end

    local ty = unionType(t)
    ty.alias = n.alias

    return ty
end

-- Maps type names to types.
local typeEnv = {
    never = neverType,
    unknown = unknownType,
    ["nil"] = nilType,
    boolean = booleanType,
    number = numberType,
    string = stringType,
}
-- Maps declaration names to types.
local typeAssociations: { read [string]: Type? } = {
    valuenever = neverType,

    print = functionType({}, {}, unknownType, unitType),
    tostring = functionType({}, { unknownType }, neverType, stringType),
}

-- The generics that a type alias is parameterized over.
local typeEnvGenericParameters: { [Type]: { read Type }? } = {}
local typeEnvOrdered: { string } = {}
local typeAssociationsOrdered = {}

-- `Sub <: Super`. Can modify bounds of either if either are Free.
-- Returns the list of free types with erroneous bounds, if there were any.
local function subtypingRelation(sub: Type, super: Type, applyBounds: boolean?): ({ Type }, { read RequiredBoundsChange })
    log(`Relation: '{ typeToString(sub) }' <: '{ typeToString(super) }'`)

    sub, super = awn.reduceTypeFunctions(sub), awn.reduceTypeFunctions(super)
    local result = isSubtypeOf(normalize(sub), normalize(assert(super))) -- TODO luau assert

    if result.holds then
        if applyBounds ~= false then
            return applyBoundsChanges(result.requiredBoundsChanges), result.requiredBoundsChanges
        else
            return checkBoundsConsistency(result.requiredBoundsChanges), result.requiredBoundsChanges
        end
    else
        return {}, {}
    end
end

-- `subtypingRelation`, but report error if relation does not hold.
local function constrainSubtype(state: InferenceState, span: caw.Span, sub: Type, super: Type)
    log(`{ caw.positionToString(span.start) }: Constraining:`)
    sub, super = awn.reduceTypeFunctions(sub), awn.reduceTypeFunctions(super)

    local erroneous = subtypingRelation(sub, assert(super)) -- TODO luau assert.

    for _, free in erroneous do
        assert(free.Kind == "Free")

        -- TODO
        -- `check` does not catch incompatible bounds errors. See the "error infer() ReadIndex bounds" test.
        local normUpper = normalize(free.UpperBound)
        local normLower = normalize(free.LowerBound)
        local r = isSubtypeOf(normLower, normUpper)

        local message = `Type error: Expected this to be '{ typeToString(free.UpperBound) }', but got '{ typeToString(free.LowerBound) }'`
        if not r.holds then
            message ..= `: { r.failedPath }.`
        else
            message ..= "."
        end

        errorReport(message, span)
    end

    awn.check(sub, assert(super), span) -- TODO luau assert.

    log("")
end

type SubstitutionState = {
    substitutions: { read [Type]: Type? },
    traversed: { [Type]: true? },
    inside: { [Type]: true? },
}

local function substituteAllIn_(ty: Type, state: SubstitutionState): Type
    if state.inside[ty] then
        errorReport(
            `Encountered recursive type '{ typeToString(ty) }' unexpectedly, inference result may be incorrect.`,
            missingSpan
        )
        return ty
    end
    state.inside[ty] = true

    local fullSub = state.substitutions[ty]
    if fullSub then
        fullSub = if fullSub ~= ty then substituteAllIn_(fullSub, state) else fullSub
        state.inside[ty] = nil

        return simplify(fullSub)
    end

    local replacement = ty

    if ty.Kind == "error" or ty.Kind == "never" or ty.Kind == "unknown" or ty.Kind == "Unit"
        or ty.Kind == "Primitive" or ty.Kind == "Singleton" or ty.Kind == "Generic" or ty.Kind == "Free"
    then
        replacement = ty

    elseif ty.Kind == "List" then
        replacement = listType(substituteAllIn_(ty.Read, state), substituteAllIn_(ty.Write, state))

    elseif ty.Kind == "Function" then
        local params = table.create<<Type>>(#ty.Parameters)

        for i, param in ty.Parameters do
            params[i] = substituteAllIn_(param, state)
        end

        replacement = functionType(ty.Generics, params, substituteAllIn_(ty.Variadic, state), substituteAllIn_(ty.Returns, state))

    elseif ty.Kind == "Negation" then
        replacement = negationType(substituteAllIn_(ty.Negated, state))

    elseif ty.Kind == "Union" then
        local components = table.create<<Type>>(#ty.Components)

        for i, c in ty.Components do
            components[i] = substituteAllIn_(c, state)
        end

        replacement = unionType(components)

    elseif ty.Kind == "Intersection" then
        local components = table.create<<Type>>(#ty.Components)

        for i, c in ty.Components do
            components[i] = substituteAllIn_(c, state)
        end

        replacement = intersectionType(components)

    elseif ty.Kind == "TypeInstantiation" then
        local arguments = table.create<<Type>>(#ty.Arguments)

        for i, a in ty.Arguments do
            arguments[i] = substituteAllIn_(a, state)
        end

        replacement = typeInstantiationType(ty.Subject, arguments)
    else
        unreachable(ty.Kind)
        error(`Unreachable.`)
    end

    state.traversed[replacement] = true
    state.traversed[ty] = true

    state.inside[ty] = nil
    return replacement
end

local function substituteAllIn(ty: Type, substitutions: { read [Type]: Type? }): Type
    return substituteAllIn_(ty, {
        substitutions = substitutions,
        traversed = {},
        inside = {},
    })
end

type FreeTypeSubstitution = {
    Polarity: Polarity,
    With: Type,
}

type GatherFreeTypeSubstitutionsOptions = {
    read expression: caw.Expression?,
    read polarity: Polarity,
    read alwaysConcretize: boolean,
    read bounds: { read [Type]: { read upper: Type, read lower: Type }? }?,
    read freeTypes: { read Type? },
}

type GatherFreeTypeSubstitutionsState = {
    substitutions: { [Type]: Type? },
    generics: { Type? },
    interiorFreeTypes: { Type? },

    options: GatherFreeTypeSubstitutionsOptions,

    polarities: { [Type]: Polarity? },
    polarity: Polarity,
    inside: { [Type]: true? },
}

local function visitedWith(previousPolarity: Polarity, currentPolarity: Polarity)
    if previousPolarity == "Mixed" then
        return true
    else
        return previousPolarity == currentPolarity
    end
end

local function invert(polarity: Polarity): Polarity
    if polarity == "Positive" then
        return "Negative"
    elseif polarity == "Negative" then
        return "Positive"
    else
        return polarity
    end
end

local function polarize(current: Polarity, with: Polarity): Polarity
    if current == "Unknown" then
        return with
    elseif current == with then
        return current
    else
        return "Mixed"
    end
end

local function gatherFreeTypeSubstitutions_(state: GatherFreeTypeSubstitutionsState, ty: Type, name: string)
    assert(state.polarity == "Positive" or state.polarity == "Negative")
    local opts = state.options

    if state.inside[ty] then
        log(`gatherFreeTypeSubstitutions_: Recursion blocked: { typeToString(ty) }`)
        return
    end
    state.inside[ty] = true

    if ty.Kind == "Free" then
        local upper = ty.UpperBound
        local lower = ty.LowerBound

        if opts.bounds then
            local overwritten = opts.bounds[ty]
            if overwritten then
                upper = overwritten.upper
                lower = overwritten.lower
            end
        end

        local prevPolarity = state.polarities[ty] or "Unknown"

        -- TODO luau cast.
        if (opts.alwaysConcretize or table.find(state.options.freeTypes :: { Type }, ty)) and not visitedWith(prevPolarity, state.polarity) then
            local interiorIndex = table.find(state.interiorFreeTypes, ty)
            if interiorIndex then
                table.remove(state.interiorFreeTypes, interiorIndex)
            end

            local polarity = polarize(prevPolarity, state.polarity)
            local normUpper = normalize(upper)
            local replacement

            -- When concretizing, we always want to take the lower bound.
            if polarity == "Mixed" and not opts.alwaysConcretize then
                -- We do not support generic constraints yet. If we have an upper bound, clip it to that bound instead.
                if isUnknown(normUpper) then
                    local gen = genericType()
                    table.insert(state.generics, gen)

                    replacement = makeUnion(gen, lower)
                    log(`Introduced generic { typeToString(gen) } in { typeToString(replacement) } for { typeToString(ty) }`)
                else
                    log(`{ typeToString(ty) } will be clipped to its upper bound '{ typeToString(upper) }' even though it appears in a generic position`)
                    replacement = upper
                end
            elseif polarity == "Negative" then
                -- No source expression = don't report.
                if opts.expression and isNever(normUpper) and not normUpper.errors then
                    local nameCorrected = string.upper(string.sub(name, 1, 1)) .. string.sub(name, 2, #name)
                    errorReport(`{ nameCorrected } has been reduced to never, this function is not callable with any value.`, opts.expression.span)
                end

                replacement = upper
            else
                local normLower = normalize(lower)

                if isNever(normLower) and not normLower.errors then
                    --[[
                    local nameCorrected = string.upper(string.sub(name, 1, 1)) .. string.sub(name, 2, #name)
                    errorReport(
                        `{ nameCorrected } does not depend on any arguments and cannot be inferred from the call site.`,
                        if opts.expression then opts.expression.span else missingSpan
                    )
                    ]]--

                    log(`{ typeToString(ty) } could not be inferred in a force-concretizing context`)

                    -- TODO SPECIAL CASE.
                    if opts.alwaysConcretize then
                        replacement = unknownType
                    else
                        replacement = errorType
                    end
                else
                    replacement = lower
                end
            end

            local prevReplacement = replacement
            local prevReplacementStr = if logInference then typeToString(prevReplacement) else nil
            replacement = removeType(simplify(replacement), ty)

            log(`Replacement of { typeToString(ty) } in { state.polarity } (now { polarity }) is { prevReplacementStr }, pruned to { typeToString(replacement) }`)

            if replacement ~= ty then
                state.substitutions[ty] = replacement
                state.polarities[ty] = polarity
            end

            state.inside[ty] = nil
            gatherFreeTypeSubstitutions_(state, replacement, name)
            gatherFreeTypeSubstitutions_(state, ty.UpperBound, name)
            gatherFreeTypeSubstitutions_(state, ty.LowerBound, name)
        end

    elseif ty.Kind == "List" then
        gatherFreeTypeSubstitutions_(state, ty.Read, "readable list items of " .. name)
        state.polarity = invert(state.polarity)
        gatherFreeTypeSubstitutions_(state, ty.Write, "writable list items of " .. name)
        state.polarity = invert(state.polarity)

    elseif ty.Kind == "Function" then
        state.polarity = invert(state.polarity)

        for i, param in ty.Parameters do
            gatherFreeTypeSubstitutions_(state, param, `parameter { i } of { name }`)
        end

        gatherFreeTypeSubstitutions_(state, ty.Variadic, `variadic argument type of { name }`)

        state.polarity = invert(state.polarity)
        if ty.Returns then
            gatherFreeTypeSubstitutions_(state, ty.Returns, `return type of { name }`)
        end

    elseif ty.Kind == "Union" or ty.Kind == "Intersection" then
        for i, c in (ty :: UnionType | IntersectionType).Components do -- TODO luau cast.
            gatherFreeTypeSubstitutions_(state, c, name)
        end
    elseif ty.Kind == "Negation" then
        gatherFreeTypeSubstitutions_(state, ty.Negated, `negation of { name }`)

    elseif ty.Kind == "unknown" or ty.Kind == "never" or ty.Kind == "error" or ty.Kind == "Unit"
        or ty.Kind == "Primitive" or ty.Kind == "Generic" or ty.Kind == "Singleton"
        or ty.Kind == "TypeInstantiation"
    then
        -- Nothing.
    else
        unreachable(ty.Kind)
    end

    state.inside[ty] = nil
end

local function gatherFreeTypeSubstitutions(opts: GatherFreeTypeSubstitutionsOptions, ty: Type, name: string)
    local state: GatherFreeTypeSubstitutionsState = {
        substitutions = {},
        generics = {},
        interiorFreeTypes = table.clone(opts.freeTypes) :: { Type? },

        options = opts,

        polarities = {},
        polarity = opts.polarity,
        inside = {},
    }

    gatherFreeTypeSubstitutions_(state, ty, name)
    assert(next(state.inside) == nil)
    return state
end

type GlobalScope = {
    read kind: "Global",
    read parent: nil,
    read bindings: { read [string]: Type? },
    read aliases: { read [string]: Type? },
}

type BlockScope = {
    read kind: "Block",
    read parent: Scope,
    read bindings: { [string]: Type? },
    read aliases: { [string]: Type? },
}

type FunctionScope = {
    read kind: "Function",
    read parent: Scope,
    read bindings: { [string]: Type? },
    read aliases: { [string]: Type? },
    read freeTypes: { Type? },
    read variadic: Type,
    read returns: Type,
}

type Scope = GlobalScope | BlockScope | FunctionScope

local function findAlias(scope: Scope, alias: string): Type?
    local here = scope

    while here do
        local ty = here.aliases[alias]
        if ty then
            return ty
        end

        here = here.parent
    end

    return nil
end

local function findBinding(scope: Scope, binding: string): Type?
    local here = scope

    while here do
        local ty = here.bindings[binding]
        if ty then
            return ty
        end

        here = here.parent
    end

    return nil
end

local function blockScope(parent: Scope): BlockScope
    return {
        kind = "Block",
        parent = parent,
        bindings = {},
        aliases = {},
    }
end

type InferenceState = {
    source: string,
    currentScope: Scope,
}

type Instantiation = {
    read result: Type,
    read erroneous: { read Type? },
    read freeTypeToGeneric: { read [Type]: Type? },
    read bounds: { read [Type]: { read upper: Type, lower: Type }? }?
}

local function instantiateGenericsAtCallsite(fn: Type, callsite: Type, applyBounds: boolean?, expr: caw.Expression?): Instantiation
    local initialFn = fn
    log(`Trying to instantiate '{ typeToString(initialFn) }' with '{ typeToString(callsite) }'`)

    local gensToSubstitute = {}
    local ftyToGeneric: { [Type]: Type } = {}
    local freeTypes: { Type? } = {}
    log("Generic substitutions:")

    if fn.Kind == "Function" then
        for _, gen in fn.Generics do
            local free = freeType()
            gensToSubstitute[gen] = free
            ftyToGeneric[free] = gen
            table.insert(freeTypes, free)

            log(`* { typeToString(gen) } => { typeToString(free) }`)
        end

        log("")

        fn = functionType({}, fn.Parameters, fn.Variadic, fn.Returns)
        fn = substituteAllIn(fn, gensToSubstitute, {})
    end

    local erroneous, boundsChanges = subtypingRelation(fn, callsite, applyBounds)
    local bounds: SpeculativeBounds? = nil

    if applyBounds == false then
        local nowBounds: SpeculativeBounds = {}

        for _, change in boundsChanges do
            assert(change.Target.Kind == "Free")

            local bound = nowBounds[change.Target] or {
                upper = change.Target.UpperBound,
                lower = change.Target.LowerBound,
            }

            if change.Kind == "Upper" then
                bound.upper = makeIntersection(bound.upper, change.Upper)
            elseif change.Kind == "Lower" then
                bound.lower = makeUnion(bound.lower, change.Lower)
            else
                unreachable(change.Kind)
            end

            nowBounds[change.Target] = bound
        end

        bounds = nowBounds
    else
        bounds = nil
    end

    local instantiationResult = gatherFreeTypeSubstitutions(
        {
            polarity = "Negative",
            alwaysConcretize = false,
            bounds = bounds,
            expression = expr,
            freeTypes = freeTypes,
        },
        fn,
        "function"
    )

    if logInference then
        log(`Implicit generic instantiations:`)
        for gen, ty in instantiationResult.substitutions do
            log(`* { typeToString(gen) } => { typeToString(ty) }`)
        end
        log("")
    end

    -- TODO: This `assert` fails with:
    --[[

    function f(x, g, h)
        let a = g(x)
        let b = h(a)
        return b
    end

    function add1(a)
        return a + 1
    end

    function isTrue(a)
        return a == true
    end

    let r = f(1, add1, isTrue)

    ]]
    -- assert(#instantiationResult.generics == 0)

    -- TODO: Needs to reduce type functions without knowing what the current scope is. `TypeInstantiationType` shouldn't be referring by name.
    local instantiation = awn.reduceTypeFunctions(substituteAllIn(fn, instantiationResult.substitutions, {}))
    log(`Instantiation: '{ typeToString(initialFn) }' ~ '{ typeToString(callsite) }' => '{ typeToString(instantiation) }'{ if #erroneous > 0 then " (**erroneous**)" else "" }\n`)

    return {
        result = instantiation,
        erroneous = erroneous,
        freeTypeToGeneric = ftyToGeneric,
        bounds = bounds,
    }
end

local function typeAnnotationToType_(scope: Scope, annotation: caw.TypeAnnotation): Type
    if annotation.Kind == "Error" then
        return table.clone(errorType) -- For alias names.

    elseif annotation.Kind == "Unit" then
        return table.clone(unitType)

    elseif annotation.Kind == "Reference" then
        local ty = findAlias(scope, annotation.Reference)

        if ty then
            if typeEnvGenericParameters[ty] then
                return errorReport(`'{ annotation.Reference }' requires type arguments.`, annotation.span)
            else
                if ty.Kind ~= "Generic" and ty.Kind ~= "Free" then
                    return table.clone(ty) -- For alias names.
                else
                    return ty
                end
            end
        else
            return errorReport(`Unknown type '{ annotation.Reference }'.`, annotation.span)
        end
    elseif annotation.Kind == "List" then
        return listType(
            if annotation.Read then typeAnnotationToType_(scope, annotation.Read) else unknownType,
            if annotation.Write then typeAnnotationToType_(scope, annotation.Write) else neverType
        )

    elseif annotation.Kind == "Singleton" then
        return singletonType(annotation.Value)

    elseif annotation.Kind == "Generic" then
        local genTy = genericType(annotation.Name)
        return genTy

    elseif annotation.Kind == "Function" then
        local functionScope = blockScope(scope)
        local gens = table.create<<Type>>(#annotation.Generics)

        for i, gen in annotation.Generics do
            assert(gen.Kind == "Generic")
            local genTy = typeAnnotationToType_(functionScope, gen)
            gens[i] = genTy
            functionScope.aliases[gen.Name] = genTy
        end

        local params = table.create<<Type>>(#annotation.Parameters)
        local variadic = if annotation.Variadic then typeAnnotationToType_(functionScope, annotation.Variadic) else neverType

        for i, param in annotation.Parameters do
            params[i] = typeAnnotationToType_(functionScope, param)
        end

        local returns = typeAnnotationToType_(functionScope, annotation.Returns)
        return functionType(gens, params, variadic, returns)

    elseif annotation.Kind == "AliasInstantiation" then
        local arguments = table.create<<Type>>(#annotation.Arguments)

        for i, a in annotation.Arguments do
            arguments[i] = typeAnnotationToType_(scope, a)
        end

        local target = findAlias(scope, annotation.Name)

        if target then
            return typeInstantiationType({ Kind = "TypeAlias", Target = target }, arguments)
        else
            return typeInstantiationType({ Kind = "BuiltInTypeFunction", Name = annotation.Name }, arguments)
        end

    elseif annotation.Kind == "Negation" then
        return negationType(typeAnnotationToType_(scope, annotation.Negated))

    elseif annotation.Kind == "Union" then
        local components = table.create<<Type>>(#annotation.Components)

        for i, c in annotation.Components do
            components[i] = typeAnnotationToType_(scope, c)
        end

        return unionType(components)

    elseif annotation.Kind == "Intersection" then
        local components = table.create<<Type>>(#annotation.Components)

        for i, c in annotation.Components do
            components[i] = typeAnnotationToType_(scope, c)
        end

        return intersectionType(components)
    else
        unreachable(annotation.Kind)
        error(`Unreachable.`)
    end
end

local function typeAnnotationToType(scope: Scope, annotation: caw.TypeAnnotation): Type
    local ty = typeAnnotationToType_(scope, annotation)
    return simplify(awn.reduceTypeFunctions(ty))
end

local function currentFunctionScope(state: InferenceState): FunctionScope
    local functionScope = state.currentScope
    while functionScope.kind ~= "Function" do
        functionScope = assert(functionScope.parent)
    end

    -- TODO luau assert.
    assert(functionScope.kind == "Function")
    return functionScope
end

local function interiorFreeType(state: InferenceState)
    local free = freeType()

    local functionScope = currentFunctionScope(state)
    table.insert(functionScope.freeTypes, free)

    return free
end

local function infer(state: InferenceState, expr: caw.Expression, expected: Type?): Type
    if expr.Type == "Constant" then
        if expr.Constant.Type == "boolean" or expr.Constant.Type == "string" then
            return singletonType(expr.Constant.Value)
        else
            return makeType{ Kind = "Primitive", Primitive = expr.Constant.Type }
        end

    elseif expr.Type == "Declaration" then
        local anno = if expr.Declaration.Annotation then typeAnnotationToType(state.currentScope, expr.Declaration.Annotation) else nil

        local ty = anno or expected or interiorFreeType(state)
        local value = if expr.Declaration.Value then infer(state, expr.Declaration.Value, ty) else nilType

        simplify(value)
        constrainSubtype(state, if expr.Declaration.Value then expr.Declaration.Value.span else expr.span, value, ty)

        state.currentScope.bindings[expr.Declaration.Name] = anno or ty
        table.insert(typeAssociationsOrdered, expr.Declaration.Name)

        return ty

    elseif expr.Type == "Reference" then
        local name = expr.Reference
        local ty = findBinding(state.currentScope, name)

        if ty then
            return ty
        else
            return errorReport(`Invalid reference '{ name }'.`, expr.span)
        end

    elseif expr.Type == "List" then
        local itemsTy = if expected and expected.Kind == "List" then expected.Read else interiorFreeType(state)

        for _, item in expr.List do
            local currentItemTy = infer(state, item, itemsTy)
            constrainSubtype(state, item.span, currentItemTy, itemsTy)
        end

        return listType(itemsTy, itemsTy)

    elseif expr.Type == "ReadIndex" then
        local itemsTy = expected or interiorFreeType(state)
        local neededListType = listType(itemsTy, neverType)

        local listTy = infer(state, expr.List, neededListType)
        local indexTy = infer(state, expr.Index, numberType)

        -- This can end up as `{ 'a } <: { T }`. The subtype constraint, in that case, can fail on `'a` and not `{ 'a }`
        -- (if there are incompatible bounds), so we use the whole expression's span instead of the list's span for error reporting.
        constrainSubtype(state, expr.span, listTy, neededListType)
        constrainSubtype(state, expr.Index.span, indexTy, numberType)

        return itemsTy

    elseif expr.Type == "WriteIndex" then
        local itemsTy = expected or interiorFreeType(state)
        local neededListType = listType(unknownType, itemsTy)

        local listTy = infer(state, expr.List, neededListType)
        local indexTy = infer(state, expr.Index, numberType)

        -- This can end up as `{ 'a } <: { T }`. The subtype constraint, in that case, can fail on `'a` and not `{ 'a }`
        -- (if there are incompatible bounds), so we use the whole expression's span instead of the list's span for error reporting.
        constrainSubtype(state, expr.span, listTy, neededListType)
        constrainSubtype(state, expr.Index.span, indexTy, numberType)

        local valueTy = infer(state, expr.Value, itemsTy)
        constrainSubtype(state, expr.Value.span, valueTy, itemsTy)

        return valueTy

    elseif expr.Type == "UnaryOperation" then
        if expr.Operator == "-" then
            local operand = infer(state, expr.Operand, numberType)
            constrainSubtype(state, expr.Operand.span, operand, numberType)

            return numberType

        elseif expr.Operator == "#" then
            local operand = infer(state, expr.Operand, unionType({ stringType, topListType }))
            constrainSubtype(state, expr.Operand.span, operand, unionType({ stringType, topListType }))

            return numberType
        else
            unreachable(expr.Operator)
            error(`Unreachable.`)
        end

    elseif expr.Type == "BinaryOperation" then
        if expr.Operator == "=" then
            local variable = expr.Left
            local value = expr.Right

            assert(variable.Type == "Reference")
            local scope = state.currentScope

            while not scope.bindings[variable.Reference] do
                scope = scope.parent

                if not scope then
                    return errorReport(`Undefined variable '{ variable.Reference }'.`, variable.span)
                end
            end
            assert(scope)

            local ref = scope.bindings[variable.Reference]
            assert(ref)

            if scope.kind == "Global" then
                errorReport(`Cannot re-assign builtins.`, variable.span)
                return ref
            end

            constrainSubtype(state, variable.span, infer(state, value), ref)
            return ref

        elseif expr.Operator == "+" or expr.Operator == "-" or expr.Operator == "*"
            or expr.Operator == "/" or expr.Operator == "//"
        then
            local leftTy = infer(state, expr.Left, numberType)
            local rightTy = infer(state, expr.Right, numberType)

            constrainSubtype(state, expr.Left.span, leftTy, numberType)
            constrainSubtype(state, expr.Right.span, rightTy, numberType)

            return numberType

        elseif expr.Operator == ".." then
            local leftTy = infer(state, expr.Left, stringType)
            local rightTy = infer(state, expr.Right, stringType)

            constrainSubtype(state, expr.Left.span, leftTy, stringType)
            constrainSubtype(state, expr.Right.span, rightTy, stringType)

            return stringType

        elseif expr.Operator == "<" or expr.Operator == "<=" or expr.Operator == ">"
            or expr.Operator == ">="
        then
            local leftTy = infer(state, expr.Left, numberType)
            local rightTy = infer(state, expr.Right, numberType)

            constrainSubtype(state, expr.Left.span, leftTy, numberType)
            constrainSubtype(state, expr.Right.span, rightTy, numberType)

            return booleanType

        elseif expr.Operator == "==" or expr.Operator == "~=" then
            return booleanType

        elseif expr.Operator == "#" then
            return errorReport(`'#' is only valid as a unary operator.`, expr.span)
        else
            unreachable(expr.Operator)
            error(`Cannot infer '{ expr.Operator }' operations.`)
        end
    elseif expr.Type == "Function" then
        local parentScope = state.currentScope
        local freeTypes: { Type? } = {}
        local bindings = {}
        local aliases = {}
        local variadic = errorType
        local returns = errorType

        local functionScope = {
            kind = "Function",
            parent = parentScope,
            aliases = aliases,
            bindings = bindings,
            freeTypes = freeTypes,
            variadic = variadic,
            returns = returns,
        }

        local gens = table.create<<Type?>>(#expr.Function.Parameters)

        for _, gen in expr.Function.Generics do
            assert(gen.Kind == "Generic")

            local genTy = typeAnnotationToType(functionScope, gen)
            aliases[gen.Name] = genTy
            table.insert(gens, genTy)
        end

        local params = table.create<<Type>>(#expr.Function.Parameters)

        for i, param in expr.Function.Parameters do
            local ty = if param.Annotation then typeAnnotationToType(functionScope, param.Annotation)
                        else if expected and expected.Kind == "Function" then expected.Parameters[i] or interiorFreeType(state)
                        else interiorFreeType(state)

            params[i] = ty
            bindings[param.Name] = ty

            if ty.Kind == "Free" then
                table.insert(freeTypes, ty)
            end
        end

        if expr.Function.Variadic.Present then
            variadic = freeType(state)
            table.insert(freeTypes, variadic)
        else
            variadic = neverType
        end

        if expr.Function.ReturnAnnotation then
            returns = typeAnnotationToType(functionScope, expr.Function.ReturnAnnotation)

        elseif expected and expected.Kind == "Function" then
            returns = expected.Returns
        else
            returns = freeType()
            table.insert(freeTypes, returns)
        end

        functionScope.variadic = variadic
        functionScope.returns = returns
        state.currentScope = functionScope

        local fnTy = functionType(gens, params, variadic, returns)

        if expr.Function.Name then
            parentScope.bindings[expr.Function.Name] = fnTy
            table.insert(typeAssociationsOrdered, expr.Function.Name)
        end

        for i, inner in expr.Function.Body do
            local ty = infer(state, inner)

            -- Functions may either return what a `return` expression within them provides, or their terminal expression.
            -- TODO: We need to do some analysis to determine terminal expressions. These include `return`, but also
            -- the branches of `if`s if the `if` is e.g. at the top-level.
            if i == #expr.Function.Body then
                constrainSubtype(state, expr.span, ty, functionScope.returns)
            end
        end

        -- Functions return `()` implicitly.
        if #expr.Function.Body == 0 then
            constrainSubtype(state, expr.span, unitType, functionScope.returns)
        end

        state.currentScope = parentScope

        local oldFunction = fnTy
        fnTy = functionType(gens, params, functionScope.variadic, functionScope.returns)

        -- TODO: Doesn't work, we would need to replace `oldFunction` with the substitution of `fnTy`, not `fnTy` itself,
        -- or modify the types in-place, or have some kind of indirection...

        -- We need to handle functions returning themselves (e.g. `function f() return f end`. Type should be `t1 where t1 = () -> t1`).
        -- The inner `f` is the temporary `oldFunction` type.
        fnTy = substituteAllIn(fnTy, { [oldFunction] = fnTy })

        local generalizerOptions: GatherFreeTypeSubstitutionsOptions = {
            expression = expr,
            alwaysConcretize = false,
            polarity = "Positive",
            freeTypes = functionScope.freeTypes,
        }

        log(`{ caw.positionToString(expr.span.start) }: Eliminating free types: { typeToString(fnTy) }`)
        local generalization = gatherFreeTypeSubstitutions(generalizerOptions, fnTy, "function")

        if logInference then
            log("Free type substitutions:")
            for fty, ty in generalization.substitutions do
                log(`* { typeToString(fty) } => { typeToString(ty) }{ if table.find(generalization.generics, ty) then " (introduced generic)" else "" }`)
            end
            log("")

            log(`Interior free types:`)
            for _, free in generalization.interiorFreeTypes do
                log(`* { typeToString(free) }`)
            end
            log("")
        end

        local substitutor: SubstitutionState = {
            substitutions = generalization.substitutions,
            traversed = {},
            inside = {},
        }

        fnTy = substituteAllIn_(fnTy, substitutor)
        table.move(generalization.generics, 1, #generalization.generics, #gens + 1, gens)

        -- Trim unused generics, e.g. `let x = function(f, y) return f(y) end`.
        local gensCheck = table.clone(gens)
        table.clear(gens)

        for _, gen in gensCheck do
            assert(gen.Kind == "Generic")
            if gen.Name or substitutor.traversed[gen] then
                table.insert(gens, gen)
            end
        end

        if expr.Function.Name then
            parentScope.bindings[expr.Function.Name] = fnTy
        end

        log("")
        return fnTy

    elseif expr.Type == "Return" then
        local currentFunction = currentFunctionScope(state)

        local ty = if expr.Return then infer(state, expr.Return, currentFunction.returns) else unitType
        constrainSubtype(state, if expr.Return then expr.Return.span else expr.span, ty, currentFunction.returns)

        -- The evaluation of `return` is not observable (e.g. `let x = return 5`).
        return neverType

    elseif expr.Type == "Call" then
        local currentFunction = currentFunctionScope(state)
        local arguments = table.create<<Type>>(#expr.Call.Arguments)
        local variadic = neverType
        local expectFn = nil

        local fnTy = infer(state, expr.Call.Subject)

        if fnTy.Kind == "Function" then
            local subs = {}

            for _, gen in fnTy.Generics do
                subs[gen] = freeType()
            end

            expectFn = substituteAllIn(fnTy, subs)
        end

        for i, a in expr.Call.Arguments do
            if a.Type == "VariadicArguments" then
                variadic = currentFunction.variadic
            else
                local expect = (expectFn and expectFn.Kind == "Function" and expectFn.Parameters[i]) or nil
                arguments[i] = infer(state, a, expect)
            end
        end

        local retTy = expected or interiorFreeType(state)
        local callsiteTy = functionType({}, arguments, variadic, retTy)

        --[[
            We flow the types down for IIFEs:

            let x: boolean = (function()
                return 1 --> Report error at `1`.
            end)()
        ]]--
        if fnTy.Kind ~= "error" then
            fnTy = infer(state, expr.Call.Subject, callsiteTy)
        end

        constrainSubtype(state, expr.span, fnTy, callsiteTy)
        return retTy

    elseif expr.Type == "IfCondition" then -- TODO luau cast?
        local parentScope = state.currentScope
        state.currentScope = blockScope(state.currentScope)

        infer(state, expr.Condition)

        local result = unitType

        for _, v in expr.IfBody do
            result = infer(state, v)
        end

        if expr.ElseBody then
            local last = unitType

            for _, v in expr.ElseBody do
                last = infer(state, v)
            end

            result = makeUnion(result, last)
        end

        if expected then
            constrainSubtype(state, expr.span, result, expected)
        end

        state.currentScope = parentScope
        return result

    elseif expr.Type == "VariadicArguments" then
        return currentFunctionScope(state).variadic

    elseif expr.Type == "VariadicSelection" then
        local selector = infer(state, expr.Selection)
        constrainSubtype(state, expr.Selection.span, selector, numberType)

        return currentFunctionScope(state).variadic

    elseif expr.Type == "VariadicLength" then
        return numberType

    elseif expr.Type == "TypeAliasDeclaration" then
        if findAlias(state.currentScope, expr.Name) then
            return errorReport(`Cannot re-define type '{ expr.Name }'.`, expr.span)
        end

        local typeScope = blockScope(state.currentScope)
        local gens = nil

        if #expr.Generics > 0 then
            gens = table.create<<Type>>(#expr.Generics)

            for i, gen in expr.Generics do
                assert(gen.Kind == "Generic")

                local genTy = typeAnnotationToType(state.currentScope, gen)
                gens[i] = genTy
                typeScope.aliases[gen.Name] = genTy
            end
        end

        local ty = typeAnnotationToType(typeScope, expr.Value)
        typeEnvGenericParameters[ty] = gens
        ty.alias = expr.Name
        state.currentScope.aliases[expr.Name] = ty

        table.insert(typeEnvOrdered, expr.Name)
        return unitType

    elseif expr.Type == "InvalidSyntax" then
        return errorType
    else
        unreachable(expr.Type)
        error(`Unreachable.`)
    end
end

local function reportMismatch(result: SubtypeFailure, span: caw.Span)
    local err = `Type error: `

    local as = normalizationToString(result.a)

    err ..= `'{ as }' `

    if result.variance == "Covariant" then
        err ..= "is not "
    elseif result.variance == "Contravariant" then
        err ..= "does not accept "
    else
        err ..= "is not exactly "
    end

    local bs = normalizationToString(result.b)

    err ..= `'{ bs }'`
    err ..= `. { result.failedPath }`

    if string.sub(err, #err) ~= "." then
        err ..= "."
    end

    errorReport(err, span)
end

type Ok = { read kind: "Ok", read result: Type }
type Stuck = { read kind: "Stuck" }
type Fail = { read kind: "Failed", read error: string }
type ReductionResult = Ok | Stuck | Fail

local function ok(result: Type): Ok
    return {
        kind = "Ok",
        result = result,
    }
end

local function stuck(): Stuck
    return { kind = "Stuck" }
end

local function fail(error: string): Fail
    return {
        kind = "Failed",
        error = error,
    }
end

type TypeFunction = {
    read canReducePendings: boolean,
    read tryReduce: ({ read Type? }) -> ReductionResult,
}

-- local typeFunctionsStuckOnTypeFunctions: { [Type]: { Type } } = {}

local function isSticky(ty: Type)
    return ty.Kind == "Generic" or ty.Kind == "Free" or ty.Kind == "TypeInstantiation"
end

local function stick(typeFunction: TypeFunction, me: Type, ty: Type): Stuck | false
    if isSticky(ty) and not typeFunction.canReducePendings then
        return stuck()
    --[[
    elseif ty.Kind == "TypeInstantiation" then
        if typeFunctionsStuckOnTypeFunctions[ty] then
            table.insert(typeFunctionsStuckOnTypeFunctions[ty], me)
        else
            typeFunctionsStuckOnTypeFunctions[ty] = { me }
        end

        return stuck()
    ]]--
    else
        return false
    end
end

local function issubtypeof_TypeFunction(arguments: { read Type? }): ReductionResult
    if #arguments ~= 2 then
        return fail(`Expected exactly 2 type arguments, got { #arguments } instead.`)
    end

    local a = arguments[1]
    local b = arguments[2]
    assert(a)
    assert(b)

    local na = normalize(a)
    local nb = normalize(b)

    return ok(singletonType(isSubtypeOf(na, nb).holds))
end

local function items_TypeFunction(arguments: { read Type? }): ReductionResult
    if #arguments ~= 1 then
        return fail(`Expected exactly 1 type argument, got { #arguments } instead.`)
    end

    local list = arguments[1]
    assert(list)

    local norm = normalize(list)

    if not isSubtypeOf(norm, normalize(topListType)).holds then
        return fail(`Expected list type, got '{ typeToString(list) }'.`)
    end

    if norm.lists.cofinite then
        return ok(unknownType)
    else
        local itemsTy = freeType()
        local extractTy = listType(itemsTy, neverType)
        subtypingRelation(list, extractTy)

        local result = gatherFreeTypeSubstitutions(
            {
                freeTypes = { itemsTy },
                polarity = "Positive",
                alwaysConcretize = false,
            },
            extractTy,
            "items<>"
        )

        itemsTy = substituteAllIn(itemsTy, result.substitutions)
        return ok(itemsTy)
    end
end

local function simplify_TypeFunction(arguments: { read Type? }): ReductionResult
    if #arguments ~= 1 then
        return fail(`Expected exactly 1 type argument, got { #arguments } instead.`)
    end

    return ok(awn.simplify(assert(arguments[1])))
end

local function apply_TypeFunction(arguments: { read Type? }): ReductionResult
    if #arguments ~= 2 then
        return fail(`Expected exactly 2 type arguments, got { #arguments } instead.`)
    end

    local functionTy = assert(arguments[1])
    local argumentTy = assert(arguments[2])

    if isSticky(functionTy) then
        return stuck()
    end

    local resultTy = freeType()
    local expectTy = functionType({}, { argumentTy }, neverType, resultTy)
    subtypingRelation(functionTy, expectTy)

    local result = gatherFreeTypeSubstitutions(
        {
            freeTypes = { resultTy },
            polarity = "Positive",
            alwaysConcretize = false,
        },
        expectTy,
        "apply<>"
    )

    resultTy = substituteAllIn(resultTy, result.substitutions)
    return ok(resultTy)
end

local typeFunctions: { read [string]: TypeFunction? } = {
    issubtypeof = {
        canReducePendings = false,
        tryReduce = issubtypeof_TypeFunction,
    },
    items = {
        canReducePendings = false,
        tryReduce = items_TypeFunction,
    },
    simplify = {
        canReducePendings = false,
        tryReduce = simplify_TypeFunction,
    },
    apply = {
        -- Only the first argument is required to be non-pending.
        canReducePendings = true,
        tryReduce = apply_TypeFunction,
    },
}

local function reduceTypeFunctions(ty: Type): Type
    local inited: Type

    if ty.Kind == "error" or ty.Kind == "never" or ty.Kind == "unknown"
        or ty.Kind == "Unit" or ty.Kind == "Primitive" or ty.Kind == "Singleton"
        or ty.Kind == "Generic" or ty.Kind == "Free"
    then
        inited = ty
    elseif ty.Kind == "TypeInstantiation" then
        log(`Trying to reduce '{ typeToString(ty) }'`)

        local typeFunction = if ty.Subject.Kind == "BuiltInTypeFunction" then typeFunctions[ty.Subject.Name] else nil

        if ty.Subject.Kind == "BuiltInTypeFunction" and typeFunction then
            local arguments = table.create<<Type>>(#ty.Arguments)

            for i, argument in ty.Arguments do
                argument = reduceTypeFunctions(argument)
                arguments[i] = argument

                if stick(typeFunction, ty, argument) then
                    log(`Stuck type function: '{ typeToString(ty) }' (on '{ typeToString(argument) }')`)
                    return ty
                end
            end

            local result = typeFunction.tryReduce(arguments)

            if result.kind == "Ok" then
                log(`Reduction succeeded: { typeToString(ty) } => { typeToString(result.result) }`)
                inited = result.result
            elseif result.kind == "Stuck" then
                log(`Type function stuck on reduction: '{ typeToString(ty) }'`)
                inited = ty
            elseif result.kind == "Failed" then
                inited = errorReport(result.error, missingSpan)
            else
                unreachable(result.kind)
            end
        elseif ty.Subject.Kind == "TypeAlias" then
            local aliasing = ty.Subject.Target
            local generics = typeEnvGenericParameters[aliasing]

            if generics then
                if #generics == #ty.Arguments then
                    local substitutions = {}

                    for i, gen in generics do
                        substitutions[gen] = ty.Arguments[i]
                    end

                    inited = substituteAllIn(aliasing, substitutions, {})
                    inited = reduceTypeFunctions(inited)
                else
                    inited = errorReport(`'{ aliasing.alias }' expects { #generics } type argument(s), but { #ty.Arguments } were given.`, missingSpan)
                end
            else
                inited = errorReport(`'{ aliasing.alias }' does not accept type arguments.`, missingSpan)
            end
        else
            inited = errorReport(`Invalid type function '{ ty.Subject.Name }'.`, missingSpan)
        end
    elseif ty.Kind == "Negation" then
        inited = negationType(reduceTypeFunctions(ty.Negated))

    elseif ty.Kind == "Union" then
        local components = table.create<<Type>>(#ty.Components)

        for i, c in ty.Components do
            components[i] = reduceTypeFunctions(c)
        end

        inited = unionType(components)

    elseif ty.Kind == "Intersection" then
        local components = table.create<<Type>>(#ty.Components)

        for i, c in ty.Components do
            components[i] = reduceTypeFunctions(c)
        end

        inited = intersectionType(components)

    elseif ty.Kind == "List" then
        inited = listType(reduceTypeFunctions(ty.Read), reduceTypeFunctions(ty.Write))

    elseif ty.Kind == "Function" then
        local params = table.create<<Type>>(#ty.Parameters)

        for i, param in ty.Parameters do
            params[i] = reduceTypeFunctions(param)
        end

        inited = functionType(
            ty.Generics,
            params,
            reduceTypeFunctions(ty.Variadic),
            reduceTypeFunctions(ty.Returns)
        )
    else
        unreachable(ty.Kind)
        error(`Unreachable.`)
    end

    inited.alias = ty.alias
    return inited
end

function awn.check(inferred: Type, annotation: Type, span: caw.Span)
    if annotation.Kind == "Error" then
        return
    end

    local normalizedInference = normalize(inferred)
    local normalizedAnnotation = normalize(annotation)

    local subtypeResult = isSubtypeOf(normalizedInference, normalizedAnnotation)

    if not subtypeResult.holds and not subtypeResult.surpressed then
        reportMismatch(subtypeResult, span)
    end
end

local function dumpResults(state: InferenceState)
    print("")

    for _, k in typeAssociationsOrdered do
        local t = state.currentScope.bindings[k]
        if t then
            print(`{ k }: { t.alias or typeToString(t) }`)
        end
    end

    print("")

    for _, k in typeEnvOrdered do
        local a = state.currentScope[k]

        if not a then
            continue
        end

        local gens = typeEnvGenericParameters[a]
        local gensString = ""

        if gens then
            local gensStr = table.create<<string>>(#gens)

            for i, gen in gens do
                gensStr[i] = typeToString(gen)
            end

            gensString = `<{ table.concat(gensStr, ", ") }>`
        end

        print(`type { k }{ gensString } = { typeToString(a) }`)
    end

    print("")
end

export type SolverResult = {
    read typeErrors: { read caw.Diagnostic? },
    read localTypeEnv: { read [string]: Type? },
    read localTypeAssociations: { read [string]: Type? },
}

function awn.run(source: string, block: caw.Block, options: { read LogInference: boolean, read DumpResults: boolean? }): SolverResult
    table.clear(typeEnvOrdered)
    typeErrors = {}

    logInference = options.LogInference

    local state: InferenceState = {
        source = source,
        currentScope = {
            kind = "Function",

            parent = {
                kind = "Global",
                bindings = typeAssociations,
                aliases = typeEnv,
            },

            bindings = {},
            aliases = {},
            variadic = neverType, -- Top-level scope receives no arguments.
            returns = unitType,   -- Top-level scope should not return anything.
            freeTypes = {},
        },
    }

    for _, expr in block do
        infer(state, expr)
    end

    local targetFreeTypes: { Type } = {}
    local concretization: GatherFreeTypeSubstitutionsState = {
        substitutions = {},
        generics = {},
        interiorFreeTypes = {},

        options = {
            polarity = "Positive",
            freeTypes = targetFreeTypes,
            alwaysConcretize = true,
        },

        polarity = "Positive",
        polarities = {},
        inside = {},
    }

    log(`\nTop-level concretization:`)

    for s, ty in state.currentScope.bindings do
        targetFreeTypes[1] = ty
        gatherFreeTypeSubstitutions_(concretization, ty, `top-level binding '{ s }'`)

        local sub = concretization.substitutions[ty]
        if sub then
            log(`* { typeToString(ty) } => { typeToString(sub) }`)
        end
    end

    for s, ty in state.currentScope.bindings do
        state.currentScope.bindings[s] = substituteAllIn(ty, concretization.substitutions)
    end

    if options.DumpResults then
        dumpResults(state)
    end

    return {
        typeErrors = typeErrors,
        localTypeEnv = state.currentScope.aliases,
        localTypeAssociations = state.currentScope.bindings,
    }
end

awn.normalize = normalize
awn.isSubtypeOf = isSubtypeOf
awn.isSupertypeOf = isSupertypeOf
awn.isExactly = isExactly
awn.isUnknown = isUnknown
awn.isNever = isNever
awn.isListSubtypeOf = isListSubtypeOf

awn.intersect = intersect
awn.negate = negate
awn.union = union

awn.normalizationToType = normalizationToType

awn.typeToString = typeToString
awn.simplify = simplify

awn.instantiateGenericsAtCallsite = instantiateGenericsAtCallsite
awn.reduceTypeFunctions = reduceTypeFunctions

awn.makeType = makeType

awn.errorType = errorType
awn.neverType = neverType
awn.unknownType = unknownType
awn.unitType = unitType
awn.nilType = nilType
awn.booleanType = booleanType
awn.numberType = numberType
awn.stringType = stringType
awn.topListType = topListType
awn.topFunctionType = topFunctionType

awn.freeType = freeType
awn.genericType = genericType
awn.typeInstantiationType = typeInstantiationType
awn.singletonType = singletonType
awn.listType = listType
awn.functionType = functionType
awn.negationType = negationType
awn.unionType = unionType
awn.intersectionType = intersectionType

return table.freeze(awn)
