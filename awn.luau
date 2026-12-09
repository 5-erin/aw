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
-- "Negative" = Appears in contravariant positions only, take upper bound when eliminating.
-- "Positive" = Appears in covariant positions only, take lower bound when eliminating.
-- "Mixed"    = Appears in both kinds of positions, generalize.
type Polarity = "Unknown" | "Negative" | "Positive" | "Mixed"

-- `[T <:] 'a [<: U]`.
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
type PendingExpansionType = {
    read Kind: "PendingExpansion",
    read Name: string,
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
    | PrimitiveType
    | ListType
    | SingletonType
    | GenericType
    | FunctionType
    | PendingExpansionType
    | NegationType
    | UnionType
    | IntersectionType
    | FreeType

type TypeShared = { AliasName: string? }

export type Type = TypeData & TypeShared

type NormalizedBooleanType = {
    read hasTrue: boolean,
    read hasFalse: boolean
}

type NormalizedStringType = {
    -- If `true`, we start from `string` and `singletons` are an intersection of negations with us.
    -- If `false`, we start from `never` and `singletons` are a union.
    read cofinite: boolean,
    read singletons: { read [string]: nil | true },
}

type NormalizedListType = {
    -- If `true`, `read` and `write` must be `never`, and we're the top.
    -- If `false`, we're `{ read read, write write }`.
    read cofinite: boolean,
    read read: NormalizedType,
    read write: NormalizedType,
}

type NormalizedFunctionComponentType = {
    read generics: { read Type? },
    read parameters: { read NormalizedType? },
    read variadic: NormalizedType,
    read returns: NormalizedType,
}

type NormalizedFunctionType = {
    -- `nil` = top 'function' type.
    read components: { read NormalizedFunctionComponentType? }?
}

export type NormalizedType = {
    aliasName: string?,
    read errors:   boolean,
    read units:    boolean,
    read nils:     boolean,
    read booleans: NormalizedBooleanType,
    read numbers:  boolean,
    read strings:  NormalizedStringType,
    -- TODO: This shouldn't be optional.
    read lists: NormalizedListType?,
    -- `nil` = not present.
    read functions: NormalizedFunctionType?,
    -- Union of generic/free/pending expansion types. Key is the type, value is what it is being intersected with
    -- (by default, `unknown`.)
    read pending: { read [Type]: NormalizedType? }?,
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

local function pendingExpansionType(name: string, arguments: { read Type })
    return makeType{
        Kind = "PendingExpansion",
        Name = name,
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

local missingSpan = {
    start = { line = 1, column = 1, offset = 1 },
    stop = { line = 1, column = 1, offset = 1 }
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
            log(`Effective reduction of { awn.typeToString(haystack) } to { awn.typeToString(needle) }`)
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
        strings = { cofinite = false, singletons = {} },
        lists = nil,
        functions = nil,
    }
end

local function normalizedUnknown(): NormalizedType
    return {
        errors = false,
        units = true,
        nils = true,
        booleans = { hasTrue = true, hasFalse = true },
        numbers = true,
        strings = { cofinite = true, singletons = {} },
        lists = { cofinite = true, read = normalizedNever(), write = normalizedNever() },
        functions = {},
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
    return not s.cofinite and next(s.singletons :: any) == nil
end

local function isStringTop(s: NormalizedStringType)
    -- TODO luau cast.
    return s.cofinite and next(s.singletons :: any) == nil
end

local function isNever(n: NormalizedType)
    return not n.units
        and not n.nils
        and isBooleanNever(n.booleans)
        and not n.numbers
        and isStringNever(n.strings)
        and not n.lists
        and not n.functions
        and not n.pending
end

local function isUnknown(n: NormalizedType)
    -- Check for all tops.
    return not not (
        n.units
        and n.nils
        and isBooleanTop(n.booleans)
        and n.numbers
        and isStringTop(n.strings)
        and (n.lists and n.lists.cofinite)
        and (n.functions and not n.functions.components)
    )
end

-- Some types do not support negation with the current normalization implementation (discrete a.k.a. non-top lists and functions).
-- The "pending" types (generics, type function instances, and free types), however, have no theoretical negation.
local function hasNonNegatables(n: NormalizedType): boolean
    return not not (
        (n.lists and not n.lists.cofinite)
        or (n.functions and n.functions.components)
        -- TODO luau cast.
        or (n.pending and next(n.pending :: any) ~= nil)
    )
end

local function negate(n: NormalizedType): NormalizedType
    local errors = n.errors

    if hasNonNegatables(n) then
        errorReport(`Type has non-negatables, such as discrete (non-top) lists, functions, generics, type functions, or free types.`, missingSpan)
        errors = true
    end

    local strings = { cofinite = not n.strings.cofinite, singletons = n.strings.singletons }

    return {
        errors = errors,
        units = not n.units,
        nils = not n.nils,
        booleans = { hasTrue = not n.booleans.hasTrue, hasFalse = not n.booleans.hasFalse },
        numbers = not n.numbers,
        strings = strings,
        lists = if n.lists then nil else { cofinite = true, read = normalizedNever(), write = normalizedNever() },
        functions = if n.functions then nil else {},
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

    local strings = { cofinite = false, singletons = {} }

    do
        local aStrings = a.strings
        local bStrings = b.strings
        local aSingles = aStrings.singletons
        local bSingles = bStrings.singletons

        -- `"a" | "b"`
        if not aStrings.cofinite and not bStrings.cofinite then
            local singles: { [string]: true } = {}

            for s, _ in aSingles do
                singles[s] = true
            end

            for s, _ in bSingles do
                singles[s] = true
            end

            strings = { cofinite = false, singletons = singles }
        -- `"a" | (string & ~"b")`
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

            strings = { cofinite = true, singletons = singles }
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

            strings = { cofinite = true, singletons = singles }
        end
    end

    local lists = nil

    if a.lists and b.lists then
        if a.lists.cofinite or b.lists.cofinite then
            lists = { cofinite = true, read = normalizedNever(), write = normalizedNever() }
        else
            lists = {
                cofinite = false,
                read = union(a.lists.read, b.lists.read),
                write = awn.intersect(a.lists.write, b.lists.write),
            }
        end
    else
        lists = a.lists or b.lists
    end

    local functions = nil

    if a.functions and b.functions then
        local aComponents = a.functions.components
        local bComponents = b.functions.components

        if aComponents and bComponents then
            local components = table.create<<NormalizedFunctionComponentType>>(#aComponents + #bComponents)
            -- TODO luau cast.
            table.move(aComponents :: any, 1, #aComponents, 1, components)

            for _, bComponent in bComponents do
                local bf = { components = { bComponent } }
                local redundant = false
                local failed = false

                for i, component in components do
                    local af = { components = { component } }

                    -- If `A <: B`, then `A | B = B`.
                    if awn.isFunctionSubtypeOf(bf, af).holds then
                        redundant = true
                        break
                    elseif awn.isFunctionSubtypeOf(af, bf).holds then
                        components[i] = bComponent
                        redundant = true
                        break
                    else
                        errorReport(`Cannot union unrelated discrete function types.`, missingSpan)
                        failed = true
                        errors = true
                    end
                end

                if failed then
                    break
                end

                if not redundant then
                    table.insert(components, bComponent)
                end
            end

            functions = { components = components }
        else
            -- Top.
            functions = {}
        end
    else
        -- One is `never`.
        functions = a.functions or b.functions
    end

    local pending = nil

    if a.pending and b.pending then
        local nowPending: { [Type]: NormalizedType } = {}

        for ty, intersect in a.pending do
            local otherIntersect = b.pending[ty]

            if otherIntersect then
                -- `(T & string) | (T & nil)`
                -- ... sub `T = string?` ...
                -- `(string? & string) | (string? & nil)`
                -- a.k.a. `(string) | (nil)` a.k.a. `string?`
                -- a.k.a. `string? & string?`

                -- Union the intersectors.
                nowPending[ty] = union(intersect, otherIntersect)
            else
                nowPending[ty] = intersect
            end
        end

        for ty, intersect in b.pending do
            if nowPending[ty] then
                continue
            end

            nowPending[ty] = intersect
        end

        for ty, intersect in nowPending do
            if ty.Kind == "Free" and nowPending[ty.UpperBound] then
                nowPending[ty] = nil
            end
        end

        pending = nowPending
    else
        pending = a.pending or b.pending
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

    local strings = { cofinite = false, singletons = {} }

    do
        local aStrings = a.strings
        local bStrings = b.strings
        local aSingles = aStrings.singletons
        local bSingles = bStrings.singletons

        -- ("hello" | "hi") & "hi"
        if not aStrings.cofinite and not bStrings.cofinite then
            local singles: { [string]: true? } = {}

            for s, _ in aSingles do
                if bSingles[s] then
                    singles[s] = true
                end
            end

            strings = { cofinite = false, singletons = singles }
        -- ~"hello" & "hi"
        elseif aStrings.cofinite and bStrings.cofinite then
            local singles: { [string]: true? } = {}

            for s, _ in aSingles do
                singles[s] = true
            end

            for s, _ in bSingles do
                singles[s] = true
            end

            strings = { cofinite = true, singletons = singles }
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

            strings = { cofinite = false, singletons = singles }
        end
    end

    local lists = nil

    if a.lists and b.lists then
        if a.lists.cofinite or b.lists.cofinite then
            lists = if a.lists.cofinite then b.lists else a.lists
        else
            lists = {
                cofinite = false,
                read = awn.intersect(a.lists.read, b.lists.read),
                write = union(a.lists.write, b.lists.write),
            }
        end
    end

    local functions = nil

    if a.functions and b.functions then
        local aComponents = a.functions.components
        local bComponents = b.functions.components

        if aComponents and bComponents then
            local components = table.create<<NormalizedFunctionComponentType>>(#aComponents + #bComponents)
            -- TODO luau cast.
            table.move(aComponents :: any, 1, #aComponents, 1, components)

            for _, bComponent in bComponents do
                local bf = { components = { bComponent } }
                local redundant = false

                for i, component in components do
                    local af = { components = { component } }

                    -- If `A <: B`, then `A & B = A`.
                    if awn.isFunctionSubtypeOf(bf, af).holds then
                        components[i] = bComponent
                        redundant = true
                        break
                    elseif awn.isFunctionSubtypeOf(af, bf).holds then
                        redundant = true
                        break
                    end
                end

                if not redundant then
                    table.insert(components, bComponent)
                end
            end

            functions = { components = components }
        else
            functions = { components = aComponents or bComponents }
        end
    end

    local pending: { [Type]: NormalizedType }? = nil

    if a.pending then
        pending = {}

        for ty, intersectsWith in a.pending do
            local nowInside = inside or {}

            if nowInside[ty] then
                continue
            end
            nowInside[ty] = true

            local bTy = b.pending and b.pending[ty]
            pending[ty] = intersect(intersectsWith, bTy or b)

            nowInside[ty] = nil
        end
    end

    if b.pending then
        pending = pending or {}
        assert(pending)

        for ty, intersectsWith in b.pending do
            local nowInside = inside or {}

            if nowInside[ty] then
                --continue
            end
            nowInside[ty] = true

            local aTy = a.pending and a.pending[ty]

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
    local strings = { cofinite = false, singletons = {} }
    local lists = nil
    local functions = nil
    local pending: { [Type]: NormalizedType }? = nil

    if ty.Kind == "error" then
        errors = true
    elseif ty.Kind == "unknown" then
        units = true
        nils = true
        booleans.hasTrue = true
        booleans.hasFalse = true
        numbers = true
        strings.cofinite = true
        lists = { cofinite = true, read = normalizedNever(), write = normalizedNever() }
        functions = {}
    elseif ty.Kind == "never" then
        -- Default state.
    elseif ty.Kind == "Free" or ty.Kind == "Generic" or ty.Kind == "PendingExpansion" then
        local nowPending = pending or {}

        nowPending[ty] = normalizedUnknown()
        pending = nowPending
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
            lists = { cofinite = true, read = normalizedNever(), write = normalizedNever() }
        elseif ty.Primitive == "function" then
            functions = {}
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
            strings.singletons[ty.Value] = true :: true -- TODO luau cast.
        else
            error(`Invalid singleton kind '{ typeof(ty.Value) }'.`)
        end
    elseif ty.Kind == "List" then
        lists = { cofinite = false, read = normalize_(ty.Read, inside), write = normalize_(ty.Write, inside) }

    elseif ty.Kind == "Function" then
        local params = table.create<<NormalizedType>>(#ty.Parameters)

        for i, param in ty.Parameters do
            params[i] = normalize_(param, inside)
        end

        functions = {
            components = {
                {
                    generics = ty.Generics,
                    parameters = params,
                    variadic = normalize_(ty.Variadic, inside),
                    returns = normalize_(ty.Returns, inside),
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

    n.aliasName = ty.AliasName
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

type SubtypingResult =
    | {
        read holds: true,
        read errorSurpressed: nil,
        read failedPath: nil,
        -- Changes to free type bounds we need to make so that the relation holds.
        read requiredBoundsChanges: { read RequiredBoundsChange },
      }
    | {
        read holds: false,
        read errorSurpressed: boolean,
        read failedPath: string,
      }

local function subtypeSuccess(changes: { read RequiredBoundsChange }?, variance: SubtypingVariance?): SubtypingResult
    return {
        holds = true,
        variance = variance or "Covariant",
        requiredBoundsChanges = changes or {},
    }
end

-- TODO luau `surpressed` and `failed` being inferred as `unknown`?
local function subtypeFailure(surpressed: boolean, failed: string, variance: SubtypingVariance?): SubtypingResult
    return {
        holds = false,
        errorSurpressed = surpressed,
        variance = variance or "Covariant",
        failedPath = failed
    }
end

local function normalizedNil()
    return normalize(nilType)
end

local function normalizedBoolean(singleton: boolean?)
    return normalize(if singleton == nil then booleanType else singletonType(singleton))
end

local function normalizedString(singleton: string?)
    return normalize(if singleton == nil then stringType else singletonType(singleton))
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
        elseif change.Kind == "Merge" then
            -- TODO
            log(`NOT IMPLEMENTED: Merge in checkBoundsConsistency`)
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

local function intersectApplicableReturns(components: { read NormalizedFunctionComponentType? }, argument: NormalizedType): NormalizedType?
    local applicable = {}

    for _, c in components do
        local param = c.parameters[1] or c.variadic

        if #c.parameters <= 1 and c.returns then
            local result = awn.isSubtypeOf(argument, param)

            if result.holds then
                applyBoundsChanges(result.requiredBoundsChanges)
                table.insert(applicable, c.returns)
            end
        end
    end

    if #applicable == 0 then
        return nil
    end

    local returned = applicable[1]

    for i = 2, #applicable do
        returned = intersect(returned, applicable[i])
    end

    return returned
end

local function decomposeToSingletons(n: NormalizedType): { NormalizedType }?
    if n.numbers or n.strings.cofinite or n.lists or n.functions or n.pending then
        return nil
    end

    local singles = {}

    if n.nils then
        table.insert(singles, normalizedNil())
    end

    if n.booleans.hasTrue then
        table.insert(singles, normalizedBoolean(true))
    end

    if n.booleans.hasFalse then
        table.insert(singles, normalizedBoolean(false))
    end

    for s, _ in n.strings.singletons do
        table.insert(singles, normalizedString(s))
    end

    return singles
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

local function isListSubtypeOf(a: NormalizedListType, b: NormalizedListType): SubtypingResult
    local r1 = awn.isSubtypeOf(a.read, b.read)
    if not r1.holds then
        return r1
    end

    local r2 = awn.isSupertypeOf(a.write, b.write)
    if not r2.holds then
        return r2
    end

    local changes: { RequiredBoundsChange } = {}
    table.move(r1.requiredBoundsChanges, 1, #r1.requiredBoundsChanges, 1, changes)
    table.move(r2.requiredBoundsChanges, 1, #r2.requiredBoundsChanges, #changes + 1, changes)

    return {
        holds = true,
        errorSurpressed = r1.errorSurpressed or r2.errorSurpressed,
        requiredBoundsChanges = changes,
    }
end

function awn.isFunctionSubtypeOf(a: NormalizedFunctionType, b: NormalizedFunctionType): SubtypingResult
    -- `((A) -> B) & ((C) -> D) & ... <: function`
    if not b.components then
        return subtypeSuccess()
    end

    -- `function </: ((A) -> B) & ((C) -> D) & ...`
    if not a.components then
        return subtypeFailure(false, `Unexpected 'top' function type.`)
    end

    local requiredChanges = {}

    for i, cb in b.components do
        local singles = nil

        if #cb.parameters == 1 and isNever(cb.variadic) then
            singles = decomposeToSingletons(assert(cb.parameters[1]))
        end

        if singles then
            for _, single in singles do
                local car = intersectApplicableReturns(a.components, single)

                if not car then
                    return subtypeFailure(false, `No overload accepts '{ normalizationToString(single) }'.`)
                end

                if cb.returns then
                    local result = awn.isSubtypeOf(car, cb.returns)

                    if result.holds then
                        -- TODO luau cast.
                        table.move(result.requiredBoundsChanges, 1, #result.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
                    else
                        return subtypeFailure(false, `With '{ normalizationToString(single) }': { result.failedPath }`)
                    end
                end
            end
        else
            local found = false
            local failed = {}

            for ica, ca in a.components do
                local signature = normalizedFunctionComponentToString(ca)

                if #ca.parameters ~= #cb.parameters and isNever(ca.variadic) then
                    table.insert(failed, `'{ signature }' has a differing number of parameters.`)
                    continue
                end

                local paramsMatched = true
                local instantiate = #ca.generics > 0
                local nonInstantiated = signature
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
                                `'{ awn.typeToString(gen) }' would have to be a subtype of '{ awn.typeToString(bound.upper) }'`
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
                    assert(instantiatedNorm.functions and instantiatedNorm.functions.components and #instantiatedNorm.functions.components > 0)

                    ca = assert(instantiatedNorm.functions.components[1])
                    signature = normalizedFunctionComponentToString(ca)
                end

                if instantiationFailed then
                    continue
                end

                for i, bParam in cb.parameters do
                    local param = ca.parameters[i] or ca.variadic
                    local paramResult = awn.isSupertypeOf(param, bParam)

                    if paramResult.holds then
                        -- TODO luau cast.
                        table.move(paramResult.requiredBoundsChanges, 1, #paramResult.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
                    else
                        local paramStr = normalizationToString(assert(cb.parameters[i]))
                        table.insert(
                            failed,
                            `'{ signature }'{ if instantiate then " (instantiation of '" .. nonInstantiated .. "')" else "" }`
                                .. ` does not accept parameter #{ i } '{ paramStr }': { paramResult.failedPath }`
                        )

                        paramsMatched = false
                    end
                end

                if #cb.parameters == 0 then
                    local variadicResult = awn.isSupertypeOf(ca.variadic, cb.variadic)

                    if variadicResult.holds then
                        -- TODO luau cast.
                        table.move(variadicResult.requiredBoundsChanges, 1, #variadicResult.requiredBoundsChanges, #requiredChanges + 1, requiredChanges :: any)
                    else
                        local paramStr = normalizationToString(cb.variadic)
                        table.insert(
                            failed,
                            `'{ signature }'{ if instantiate then " (instantiation of '" .. nonInstantiated .. "')" else "" }`
                                .. ` does not accept variadics '...{ paramStr }': { variadicResult.failedPath }`
                        )

                        paramsMatched = false
                    end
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
                            `'{ signature }'{ if instantiate then " (instantiation of '" .. nonInstantiated .. "')" else "" } does not return '{ normalizationToString(cb.returns) }'.`
                        )
                        continue
                    end
                end

                found = true
                break
            end

            if not found then
                local paramStrings = table.create<<string>>(#cb.parameters)

                for i, param in cb.parameters do
                    paramStrings[i] = normalizationToString(param)
                end

                local signature = `({ table.concat(paramStrings, ", ") }) -> { if cb.returns then normalizationToString(cb.returns) else "()" }`

                if #b.components > 1 then
                    return subtypeFailure(false, `No compatible overload was found for #{ i } '{ signature }':\n* { table.concat(failed, "\n* ") }`)
                else
                    return subtypeFailure(false, `\n* { table.concat(failed, "\n* ") }`)
                end
            end
        end
    end

    return subtypeSuccess(requiredChanges)
end

local function freeTypesOf(n: NormalizedType): { Type }?
    if not n.pending then
        return nil
    end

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
        nils = n.nils,
        booleans = n.booleans,
        numbers = n.numbers,
        strings = n.strings,
        lists = n.lists,
        functions = n.functions,
    }
end
]]--

local function isSubtypeOf(a: NormalizedType, b: NormalizedType): SubtypingResult
    local freeChanges: { RequiredBoundsChange } = {}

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
            table.insert(freeChanges, rbc)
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
            table.insert(freeChanges, rbc)
        end
    end

    if next(freeChanges) ~= nil then
        return subtypeSuccess(freeChanges)
    end

    local surpressed = a.errors or b.errors

    if a.units and not b.units then
        return subtypeFailure(surpressed, "Unexpected `()`.")
    end

    if a.nils and not b.nils then
        return subtypeFailure(surpressed, "Unexpected `nil`.")
    end

    if a.booleans.hasTrue and not b.booleans.hasTrue then
        return subtypeFailure(surpressed, "Unexpected `true`.")
    elseif a.booleans.hasFalse and not b.booleans.hasFalse then
        return subtypeFailure(surpressed, "Unexpected `false`.")
    end

    if a.numbers and not b.numbers then
        return subtypeFailure(surpressed, "Unexpected `number`.")
    end

    -- `string </: "a" | "b" | ...`
    if a.strings.cofinite and not b.strings.cofinite then
        return subtypeFailure(surpressed, "Unexpected `string`.")
    elseif not a.strings.cofinite and b.strings.cofinite then
        for s, _ in a.strings.singletons do
            if b.strings.singletons[s] then
                return subtypeFailure(surpressed, `\`"{ s }"\` was excluded.`)
            end
        end
    elseif a.strings.cofinite and b.strings.cofinite then
        for s, _ in b.strings.singletons do
            if not a.strings.singletons[s] then
                return subtypeFailure(surpressed, `Missing negation \`"{ s }"\``)
            end
        end
    elseif not a.strings.cofinite and not b.strings.cofinite then
        for s, _ in a.strings.singletons do
            if not b.strings.singletons[s] then
                return subtypeFailure(surpressed, `Unexpected \`"{ s }"\``)
            end
        end
    end

    local requiredChanges: { RequiredBoundsChange } = {}

    if a.lists and not b.lists then
        return subtypeFailure(surpressed, `Unexpected list.`)
    end

    if a.lists then
        assert(b.lists)
        -- `list </: { T }`
        if a.lists.cofinite and not b.lists.cofinite then
            return subtypeFailure(surpressed, "Unexpected `list`.")
        elseif not a.lists.cofinite and b.lists.cofinite then
            -- TODO.
            -- if isListSubtypeOf(a.lists, b.lists).holds then
            --     return subtypeFailure(surpressed, "List was excluded.")
            -- end

        elseif a.lists.cofinite and b.lists.cofinite then
            local r = isListSubtypeOf(b.lists, a.lists)
            if not r.holds then
                return subtypeFailure(surpressed, "Incorrect list negation.")
            end

            table.move(r.requiredBoundsChanges, 1, #r.requiredBoundsChanges, #requiredChanges + 1, requiredChanges)

        elseif not a.lists.cofinite and not b.lists.cofinite then
            local r = isListSubtypeOf(a.lists, b.lists)
            if not r.holds then
                return subtypeFailure(surpressed, "Incompatible list type.")
            end

            table.move(r.requiredBoundsChanges, 1, #r.requiredBoundsChanges, #requiredChanges + 1, requiredChanges)
        end
    end

    if a.functions and not b.functions then
        return subtypeFailure(surpressed, "Unexpected function.")
    -- `function </: ((A) -> B) & ((C) -> D) & ...`
    elseif a.functions and b.functions then
        local result = awn.isFunctionSubtypeOf(a.functions, b.functions)

        if result.holds then
            table.move(result.requiredBoundsChanges, 1, #result.requiredBoundsChanges, #requiredChanges + 1, requiredChanges)
        else
            return subtypeFailure(surpressed, result.failedPath)
        end
    end

    if a.pending then
        for ty, upperBound in a.pending do
            local otherBound = b.pending and b.pending[ty]
            local upperBoundResult

            if otherBound then
                upperBoundResult = isSubtypeOf(upperBound, otherBound)
            else
                upperBoundResult = isSubtypeOf(upperBound, b)
            end

            if not upperBoundResult.holds then
                return subtypeFailure(surpressed, `Unexpected \`{ awn.typeToString(ty) }{ if isUnknown(upperBound) then "" else " & " .. normalizationToString(upperBound) }\`.`)
            end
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

local genericTypeNameCount = 0
local freeTypeNameCount = 0
local typeEnv: { read [string]: Type? }
local localTypeEnv: { [string]: Type? } = {}

type ToStringOptions = {
    read Alias: string?,
    read HideFreeTypeBounds: boolean?,
    read DoNotTryNegating: boolean?,
}

type ToStringState = {
    options: ToStringOptions,
    assignedNames: { [Type]: string? },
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

            local name = ty.AliasName or `t{ state.recursiveTypeCount }`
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
            local name = string.char((genericTypeNameCount + 19) % 26 + 65)

            if genericTypeNameCount > 25 then
                name ..= genericTypeNameCount // 25 + 1
            end

            while typeEnv[name] do
                genericTypeNameCount += 1
                name = string.char((genericTypeNameCount + 19) % 26 + 65)

                if genericTypeNameCount > 25 then
                    name ..= genericTypeNameCount // 25 + 1
                end
            end

            state.assignedNames[tyvar] = name
            genericTypeNameCount += 1

            return name
        end
    end

    local function freeTypeName(tyvar: Type)
        assert(tyvar.Kind == "Free")
        local already = state.assignedNames[tyvar]

        if already then
            return already
        else
            local name = `'{ string.char(freeTypeNameCount % 26 + 97) }`

            if freeTypeNameCount > 25 then
                name ..= freeTypeNameCount // 25 + 1
            end

            state.assignedNames[tyvar] = name
            freeTypeNameCount += 1

            return name
        end
    end

    if ty.AliasName and ty.AliasName ~= opts.Alias then
        str = ty.AliasName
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
        local readNorm = normalize(ty.Read)
        local writeNorm = normalize(ty.Write)
        local r = isExactly(readNorm, writeNorm)

        if (r.holds and #r.requiredBoundsChanges == 0) or ty.Read == ty.Write then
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

        if #ty.Generics > 0 then
            local gens = table.create<<string>>(#ty.Generics)

            for i, gen in ty.Generics do
                gens[i] = typeToString_(gen, state)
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

        str ..= `({ table.concat(params, ", ") }) -> `
        str ..= if ty.Returns then typeToString_(ty.Returns, state) else "()"

    elseif ty.Kind == "PendingExpansion" then
        local arguments = table.create<<string>>(#ty.Arguments)

        for i, a in ty.Arguments do
            arguments[i] = typeToString_(a, state)
        end

        str = `{ ty.Name }<{ table.concat(arguments, ", ") }>`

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
    if not logInference then
        genericTypeNameCount = 0
        freeTypeNameCount = 0
    end

    local opts: ToStringOptions = tsopts or {}
    local state: ToStringState = {
        options = opts,
        assignedNames = if logInference then loggingAssignedNames else {},
        recursiveTypeCount = 0,
        inside = {},
        recursive = {},
        currentlyRecursing = nil,
        freeTypeDepth = 0,
        indent = "",
        wantParens = false,
    }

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
            local singles = keysOf(n.strings.singletons)
            table.sort(singles)

            for s, _ in n.strings.singletons do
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

        if n.lists then
            if n.lists.cofinite then
                table.insert(t, topListType)
            else
                if n.lists.read or n.lists.write then
                    table.insert(t, listType(
                        normalizationToType(n.lists.read),
                        normalizationToType(n.lists.write)
                    ))
                end
            end
        end

        if n.functions then
            if n.functions.components then
                local cs = table.create<<Type>>(#n.functions.components)

                for i, f in n.functions.components do
                    local params = table.create<<Type>>(#f.parameters)

                    for i, param in f.parameters do
                        params[i] = normalizationToType(param)
                    end

                    cs[i] = functionType(f.generics, params, normalizationToType(f.variadic), normalizationToType(f.returns))
                end

                if #cs == 1 then
                    table.insert(t, cs[1])
                else
                    table.insert(t, intersectionType(cs))
                end
            else
                table.insert(t, topFunctionType)
            end
        end

        if n.pending then
            local pends = {}
            local pendsOrdered = keysOf(n.pending)

            table.sort(pendsOrdered, function(a: Type, b: Type)
                local as = ""
                local bs = ""

                if a.Kind == "Generic" then
                    as = a.Name or ""
                elseif a.Kind == "PendingExpansion" then
                    as = a.Name
                end

                if b.Kind == "Generic" then
                    bs = b.Name or ""
                elseif b.Kind == "PendingExpansion" then
                    bs = b.Name
                end

                return as < bs
            end)

            for _, ty in pendsOrdered do
                local inter = assert(n.pending[ty])

                if isUnknown(inter) then
                    table.insert(pends, ty)
                else
                    table.insert(pends, intersectionType({ ty, normalizationToType(inter) }))
                end
            end

            if #pends > 0 then
                if #pends == 1 then
                    table.insert(t, pends[1])
                else
                    table.insert(t, unionType(pends))
                end
            end
        end
    end

    if #t == 0 then
        local ty = table.clone(neverType)
        ty.AliasName = n.aliasName

        return ty

    elseif #t == 1 then
        local ty = t[1]

        if ty.Kind ~= "Primitive" and ty.Kind ~= "never" and ty.Kind ~= "unknown" and ty.Kind ~= "Generic" and ty.Kind ~= "Free" then
            ty = table.clone(ty)
            ty.AliasName = n.aliasName
        end

        return ty
    end

    local ty = unionType(t)
    ty.AliasName = n.aliasName

    return ty
end

-- Maps type names to types.
typeEnv = {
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
    log(`{ span.start.line }:{ span.start.column }: Constraining:`)
    sub, super = awn.reduceTypeFunctions(sub), awn.reduceTypeFunctions(super)

    local erroneous = subtypingRelation(sub, assert(super)) -- TODO luau assert.

    for _, free in erroneous do
        assert(free.Kind == "Free")

        -- TODO
        -- `check` does not catch incompatible bounds errors. See the "error infer() ReadIndex bounds" test.
        errorReport(`Type error: Expected this to be '{ typeToString(awn.simplify(free.UpperBound)) }', but got '{ typeToString(awn.simplify(free.LowerBound)) }'.`, span)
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

    elseif ty.Kind == "PendingExpansion" then
        local arguments = table.create<<Type>>(#ty.Arguments)

        for i, a in ty.Arguments do
            arguments[i] = substituteAllIn_(a, state)
        end

        replacement = pendingExpansionType(ty.Name, arguments)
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
                local normLower = normalize(lower)

                -- We do not support generic constraints yet. If we have an upper bound, clip it to that bound instead.
                if isUnknown(normUpper) then
                    local gen = genericType()
                    table.insert(state.generics, gen)

                    if isNever(normLower) or isExactly(normLower, normUpper).holds then
                        replacement = gen
                    else
                        replacement = makeUnion(gen, lower)
                    end

                    log(`Introduced generic { typeToString(gen) } in { typeToString(replacement) } for { typeToString(ty) }`)
                else
                    log(`{ typeToString(ty, { HideFreeTypeBounds = true }) } will be clipped to its upper bound '{ typeToString(upper) }' even though it appears in a generic position`)
                    replacement = upper
                end
            elseif polarity == "Negative" then
                -- No source expression = don't report.
                if opts.expression and isNever(normUpper) then
                    local nameCorrected = string.upper(string.sub(name, 1, 1)) .. string.sub(name, 2, #name)
                    errorReport(`{ nameCorrected } has been reduced to never, this function is not callable with any value.`, opts.expression.span)
                end

                replacement = upper
            else
                local normLower = normalize(lower)

                if opts.alwaysConcretize and isNever(normLower) and not normLower.errors then
                    --[[
                    local nameCorrected = string.upper(string.sub(name, 1, 1)) .. string.sub(name, 2, #name)
                    errorReport(
                        `{ nameCorrected } does not depend on any arguments and cannot be inferred from the call site.`,
                        if opts.expression then opts.expression.span else missingSpan
                    )

                    replacement = errorType
                    ]]--

                    -- TODO SPECIAL CASE.
                    replacement = unknownType
                else
                    replacement = lower
                end
            end

            local prevReplacement = replacement
            replacement = removeType(simplify(replacement), ty)

            log(`Replacement of { typeToString(ty) } in { state.polarity } (now { polarity }) is { typeToString(prevReplacement) }, pruned to { typeToString(replacement) }`)

            if replacement ~= ty then
                state.substitutions[ty] = replacement
                state.polarities[ty] = polarity
            end

            state.inside[ty] = nil
            gatherFreeTypeSubstitutions_(state, replacement, name)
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
    elseif ty.Kind == "PendingExpansion" then
        local prevPolarity = state.polarity

        state.polarity = "Positive"
        for i, argument in ty.Arguments do
            gatherFreeTypeSubstitutions_(state, argument, `argument #{ i } of { name }`)
        end

        state.polarity = "Negative"
        for i, argument in ty.Arguments do
            gatherFreeTypeSubstitutions_(state, argument, `argument #{ i } of { name }`)
        end

        state.polarity = prevPolarity
    elseif ty.Kind == "unknown" or ty.Kind == "never" or ty.Kind == "error" or ty.Kind == "Unit"
        or ty.Kind == "Primitive" or ty.Kind == "Generic" or ty.Kind == "Singleton"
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
}

type BlockScope = {
    read kind: "Block",
    read parent: Scope,
    read bindings: { [string]: Type? },
}

type FunctionScope = {
    read kind: "Function",
    -- Root function has no parent.
    read parent: Scope?,
    read bindings: { [string]: Type? },
    read freeTypes: { Type? },
    read variadic: Type,
    read returns: Type,
}

type Scope = GlobalScope | BlockScope | FunctionScope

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

    local instantiation = awn.reduceTypeFunctions(substituteAllIn(fn, instantiationResult.substitutions, {}))
    log(`Instantiation: '{ typeToString(initialFn) }' ~ '{ typeToString(callsite) }' => '{ typeToString(instantiation) }'{ if #erroneous > 0 then " (**erroneous**)" else "" }\n`)

    return {
        result = instantiation,
        erroneous = erroneous,
        freeTypeToGeneric = ftyToGeneric,
        bounds = bounds,
    }
end

local function typeAnnotationToType_(span: caw.Span, annotation: caw.TypeAnnotation): Type
    if annotation.Kind == "Error" then
        return table.clone(errorType) -- For alias names.

    elseif annotation.Kind == "Unit" then
        return table.clone(unitType)

    elseif annotation.Kind == "Reference" then
        local ty = typeEnv[annotation.Reference] or localTypeEnv[annotation.Reference]

        if ty then
            if typeEnvGenericParameters[ty] then
                return errorReport(`'{ annotation.Reference }' requires type arguments.`, span)
            else
                if ty.Kind ~= "Generic" and ty.Kind ~= "Free" then
                    return table.clone(ty) -- For alias names.
                else
                    return ty
                end
            end
        else
            return errorReport(`Unknown type '{ annotation.Reference }'.`, span)
        end
    elseif annotation.Kind == "List" then
        return listType(
            if annotation.Read then typeAnnotationToType_(span, annotation.Read) else unknownType,
            if annotation.Write then typeAnnotationToType_(span, annotation.Write) else neverType
        )

    elseif annotation.Kind == "Singleton" then
        return singletonType(annotation.Value)

    elseif annotation.Kind == "Generic" then
        local genTy = genericType(annotation.Name)

        typeEnv[annotation.Name] = genTy
        return genTy

    elseif annotation.Kind == "Function" then
        local gens = table.create<<Type>>(#annotation.Generics)

        for i, gen in annotation.Generics do
            gens[i] = typeAnnotationToType_(span, gen)
        end

        local params = table.create<<Type>>(#annotation.Parameters)
        local variadic = if annotation.Variadic then typeAnnotationToType_(span, annotation.Variadic) else neverType

        for i, param in annotation.Parameters do
            params[i] = typeAnnotationToType_(span, param)
        end

        return functionType(gens, params, variadic, typeAnnotationToType_(span, annotation.Returns))

    elseif annotation.Kind == "AliasInstantiation" then
        local arguments = table.create<<Type>>(#annotation.Arguments)

        for i, a in annotation.Arguments do
            arguments[i] = typeAnnotationToType_(span, a)
        end

        return pendingExpansionType(annotation.Name, arguments)

    elseif annotation.Kind == "Negation" then
        return negationType(typeAnnotationToType_(span, annotation.Negated))

    elseif annotation.Kind == "Union" then
        local components = table.create<<Type>>(#annotation.Components)

        for i, c in annotation.Components do
            components[i] = typeAnnotationToType_(span, c)
        end

        return unionType(components)

    elseif annotation.Kind == "Intersection" then
        local components = table.create<<Type>>(#annotation.Components)

        for i, c in annotation.Components do
            components[i] = typeAnnotationToType_(span, c)
        end

        return intersectionType(components)
    else
        unreachable(annotation.Kind)
        error(`Unreachable.`)
    end
end

local function typeAnnotationToType(span: caw.Span, annotation: caw.TypeAnnotation): Type
    local ty = typeAnnotationToType_(span, annotation)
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

local function blockScope(state: InferenceState): BlockScope
    return {
        kind = "Block",
        parent = state.currentScope,
        bindings = {},
    }
end

local function infer(state: InferenceState, expr: caw.Expression, expected: Type?): Type
    if expr.Type == "Constant" then
        if expr.Constant.Type == "boolean" or expr.Constant.Type == "string" then
            return singletonType(expr.Constant.Value)
        else
            return makeType{ Kind = "Primitive", Primitive = expr.Constant.Type }
        end

    elseif expr.Type == "Declaration" then
        local anno = if expr.Declaration.Annotation then typeAnnotationToType(expr.span, expr.Declaration.Annotation) else nil

        local ty = anno or expected or interiorFreeType(state)
        local value = if expr.Declaration.Value then infer(state, expr.Declaration.Value, ty) else nilType

        constrainSubtype(state, if expr.Declaration.Value then expr.Declaration.Value.span else expr.span, value, ty)

        state.currentScope.bindings[expr.Declaration.Name] = anno or ty
        table.insert(typeAssociationsOrdered, expr.Declaration.Name)

        return ty

    elseif expr.Type == "Reference" then
        local name = expr.Reference

        local scope = state.currentScope

        while scope do
            local referred = scope.bindings[name]
            if referred then
                return referred
            end

            scope = scope.parent
        end

        return errorReport(`Invalid reference '{ name }'.`, expr.span)

    elseif expr.Type == "List" then
        local itemsTy = if expected and expected.Kind == "List" and expected.Read.Kind ~= "Generic" then expected.Read else interiorFreeType(state)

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
        local variadic
        local returns

        local gens = table.create<<Type?>>(#expr.Function.Parameters)

        for _, gen in expr.Function.Generics do
            local genTy = typeAnnotationToType(expr.span, gen)
            typeEnv[gen.Name] = genTy
            table.insert(gens, genTy)
        end

        local params = table.create<<Type>>(#expr.Function.Parameters)

        for i, param in expr.Function.Parameters do
            local ty = if param.Annotation then typeAnnotationToType(expr.span, param.Annotation)
                        else if expected and expected.Kind == "Function" then expected.Parameters[i] or interiorFreeType(state)
                        else interiorFreeType(state)

            params[i] = ty
            bindings[param.Name] = ty

            if ty.Kind == "Free" then
                table.insert(freeTypes, ty)
            end
        end

        if expr.Function.Variadic.Present then
            variadic = freeType()
            table.insert(freeTypes, variadic)
        else
            variadic = neverType
        end

        if expr.Function.ReturnAnnotation then
            returns = typeAnnotationToType(expr.span, expr.Function.ReturnAnnotation)
        elseif expected and expected.Kind == "Function" then
            if expected.Returns == nil then
                returns = unitType
            else
                returns = expected.Returns
            end
        else
            returns = freeType()
            table.insert(freeTypes, returns)
        end

        local functionScope = {
            kind = "Function",
            parent = parentScope,
            bindings = bindings,
            freeTypes = freeTypes,
            variadic = variadic,
            returns = returns,
        }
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

        log(`{ expr.span.start.line }:{ expr.span.start.column }: Eliminating free types: { typeToString(fnTy) }`)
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
        local fnTy = infer(state, expr.Call.Subject)
        local arguments = table.create<<Type>>(#expr.Call.Arguments)
        local variadic = neverType

        for i, a in expr.Call.Arguments do
            if a.Type == "VariadicArguments" then
                variadic = currentFunction.variadic
            else
                local expect = (fnTy.Kind == "Function" and fnTy.Parameters[i]) or nil
                arguments[i] = infer(state, a, expect)
            end
        end

        local callsiteTy = functionType({}, arguments, variadic, expected or interiorFreeType(state))

        log(`{ expr.span.start.line }:{ expr.span.start.column }: Instantiating '{ typeToString(fnTy) }' with '{ typeToString(callsiteTy) }'`)

        local instantiation = instantiateGenericsAtCallsite(fnTy, callsiteTy, true, expr)
        fnTy = instantiation.result

        for free, _ in instantiation.freeTypeToGeneric do
            table.insert(currentFunction.freeTypes, free)
        end

        if #instantiation.erroneous > 0 then
            for _, free in instantiation.erroneous do
                local gen = instantiation.freeTypeToGeneric[free]
                assert(free.Kind == "Free")

                local target = if gen then `'{ awn.typeToString(gen) }'` else "Argument"
                errorReport(
                    `{ target } was expected to be '{ awn.typeToString(free.UpperBound) }' when returning, but was called in a way that it would be '{ awn.typeToString(free.LowerBound) }'.`,
                    expr.span
                )
            end

            return errorType
        end

        local normFn = if fnTy.Kind == "Free" then normalize(fnTy.UpperBound) else normalize(fnTy)

        if not normFn.functions or not isSubtypeOf(normFn, normalize(topFunctionType)).holds then
            if normFn.errors then
                return errorType
            else
                return errorReport(`'{ normalizationToString(normFn) }' is not callable.`, expr.span)
            end
        end

        assert(normFn.functions)

        if not normFn.functions.components then
            return errorReport(`The top 'function' type is not safe to call.`, expr.span)
        end

        local failed: { caw.Diagnostic } = {}

        for _, component in normFn.functions.components do
            if (#component.parameters > #arguments) or (#arguments > #component.parameters and isNever(component.variadic)) then
                table.insert(failed, {
                    message = `'{ normalizedFunctionComponentToString(component) }' expects { #component.parameters } argument(s).`,
                    span = expr.span,
                })
                continue
            end

            local boundsChanges = {}
            local allOk = true

            for i, param in component.parameters do
                local result = isSubtypeOf(normalize(arguments[i]), param)

                if result.holds then
                    table.insert(boundsChanges, result.requiredBoundsChanges)
                else
                    if not result.errorSurpressed then
                        table.insert(failed, {
                            message = `'{ normalizedFunctionComponentToString(component) }' expects argument { i } to be '{ normalizationToString(param) }': { result.failedPath }`,
                            span = expr.Call.Arguments[i].span,
                        })
                    end

                    allOk = false
                end
            end

            for i = #component.parameters + 1, #arguments do
                local result = isSubtypeOf(normalize(arguments[i]), component.variadic)

                if result.holds then
                    table.insert(boundsChanges, result.requiredBoundsChanges)
                else
                    local signature = normalizedFunctionComponentToString(component)
                    local wanted = normalizationToString(component.variadic)
                    local got = typeToString(arguments[i])
                    table.insert(failed, {
                        message = `'{ signature }' expects argument { i } to be '{ wanted }', but got '{ got }'.`,
                        span = expr.Call.Arguments[i].span,
                    })
                    allOk = false
                end
            end

            if allOk then
                for _, changes in boundsChanges do
                    applyBoundsChanges(changes)
                end

                local returns = normalizationToType(component.returns)

                if returns.Kind == "Unit" and expected then
                    return errorReport(`Function returns no value.`, expr.span)
                else
                    return returns
                end
            end
        end

        if #normFn.functions.components == 1 then
            local failure = failed[1]
            if failure then
                errorReport(failure.message, failure.span)
            end

            local returnsNorm = assert(normFn.functions.components[1]).returns
            local returns = normalizationToType(returnsNorm)

            if returns.Kind == "Unit" and expected then
                return errorReport(`Function returns no value.`, expr.span)
            else
                return returns
            end
        end

        local function overloadResolutionFailed(normError)
            if #failed > 0 then
                local str = "Failed to resolve overload:"

                for _, f in failed do
                    str ..= `\n* { f.message }\n`

                    caw.renderCodeSnippet(state.source, f, function(s)
                        str ..= s .. "\n"
                    end)
                end

                return errorReport(str, expr.span)
            else
                return errorReport(normError, expr.span)
            end
        end

        if #arguments ~= 1 then
            return overloadResolutionFailed("Internal error: Overload resolution failed but no errors were propagated.")
        end

        local normArgs = table.create<<NormalizedType>>(#arguments)

        for i, a in arguments do
            normArgs[i] = normalize(a)
        end

        local singles = decomposeToSingletons(normArgs[1])

        if singles then
            local ret = normalizedNever()
            local anySucceeded = false

            for _, single in singles do
                local thisRet = intersectApplicableReturns(normFn.functions.components, single)

                if thisRet then
                    ret = union(ret, thisRet)
                    anySucceeded = true
                end
            end

            if not anySucceeded then
                local argStrings = table.create<<string>>(#arguments)

                for i, a in arguments do
                    argStrings[i] = typeToString(a)
                end

                return overloadResolutionFailed(`No overload of '{ typeToString(fnTy) }' accepts arguments '({ table.concat(argStrings, ", ") })'.`, expr.span)
            end

            return normalizationToType(ret)
        else
            return overloadResolutionFailed(`Cannot resolve overload for non-composite argument '{ normalizationToString(normArgs[1]) }'.`, expr.span)
        end

    elseif expr.Type == "IfCondition" then -- TODO luau cast?
        local parentScope = state.currentScope
        state.currentScope = blockScope(state)

        infer(state, expr.Condition)

        local result = unitType

        for _, v in expr.IfBody do
            result = infer(state, v)
        end

        if expr.ElseBody then
            local last

            for _, v in expr.ElseBody do
                last = infer(state, v)
            end

            if last then
                result = makeUnion(result, last)
            end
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
        if typeEnv[expr.Name] or localTypeEnv[expr.Name] then
            return errorReport(`Cannot re-define type '{ expr.Name }'.`, expr.span)
        end

        local gens = nil

        if #expr.Generics > 0 then
            gens = table.create<<Type>>(#expr.Generics)

            for i, gen in expr.Generics do
                assert(gen.Kind == "Generic")

                local genTy = typeAnnotationToType(expr.span, gen)
                gens[i] = genTy
                localTypeEnv[gen.Name] = genTy
            end
        end

        local ty = typeAnnotationToType(expr.span, expr.Value)
        typeEnvGenericParameters[ty] = gens
        ty.AliasName = expr.Name

        if gens then
            for _, genTy in gens do
                assert(genTy.Kind == "Generic")
                localTypeEnv[assert(genTy.Name)] = nil
            end
        end

        localTypeEnv[expr.Name] = ty
        table.insert(typeEnvOrdered, expr.Name)

        return errorType
    elseif expr.Type == "InvalidSyntax" then
        return errorType
    else
        unreachable(expr.Type)
        error(`Unreachable.`)
    end
end

local function reportMismatch(a: Type, na: NormalizedType, b: Type, nb: NormalizedType, span: caw.Span, result: SubtypingResult)
    local err = `Type error: `

    local as = typeToString(a)
    local nas = normalizationToString(na)

    err ..= `'{ as }' `

    if nas ~= as then
        err ..= `(aka '{ nas }') `
    end

    err ..= "is not a subtype of "

    --[[
    if result.Variance == "Covariant" then
        err ..= "a subtype of "
    elseif result.Variance == "Contravariant" then
        err ..= "a supertype of "
    else
        err ..= "exactly "
    end
    ]]--

    local bs = typeToString(b)
    local nbs = normalizationToString(nb)

    err ..= `'{ bs }'`

    if nbs ~= bs then
        err ..= ` (aka '{ nbs }')`
    end

    err ..= `. { result.failedPath }`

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
    read canReduceGenerics: boolean,
    read tryReduce: ({ read Type }) -> ReductionResult,
}

-- local typeFunctionsStuckOnTypeFunctions: { [Type]: { Type } } = {}

local function stick(typeFunction: TypeFunction, me: Type, ty: Type): Stuck | false
    if (ty.Kind == "Generic" and not typeFunction.canReduceGenerics) or ty.Kind == "Free" or ty.Kind == "PendingExpansion" then
        return stuck()
    --[[
    elseif ty.Kind == "PendingExpansion" then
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

local function issubtypeof_TypeFunction(arguments: { read Type }): ReductionResult
    if #arguments ~= 2 then
        return fail(`Expected exactly 2 type arguments, got { #arguments } instead.`)
    end

    local a = arguments[1]
    local b = arguments[2]

    local na = normalize(a)
    local nb = normalize(b)

    return ok(singletonType(isSubtypeOf(na, nb).holds))
end

local function items_TypeFunction(arguments: { read Type }): ReductionResult
    if #arguments ~= 1 then
        return fail(`Expected exactly 1 type argument, got { #arguments } instead.`)
    end

    local norm = normalize(arguments[1])

    if not isSubtypeOf(norm, normalize(topListType)).holds then
        return fail(`Expected list type, got '{ typeToString(arguments[1]) }'.`)
    end

    if norm.lists then
        if norm.lists.cofinite then
            return ok(unknownType)
        else
            return ok(normalizationToType(norm.lists.read))
        end
    else
        return ok(neverType)
    end
end

local function simplify_TypeFunction(arguments: { read Type }): ReductionResult
    if #arguments ~= 1 then
        return fail(`Expected exactly 1 type argument, got { #arguments } instead.`)
    end

    return ok(awn.simplify(arguments[1]))
end

local typeFunctions: { [string]: TypeFunction? } = {
    issubtypeof = {
        canReduceGenerics = false,
        tryReduce = issubtypeof_TypeFunction,
    },
    items = {
        canReduceGenerics = false,
        tryReduce = items_TypeFunction,
    },
    simplify = {
        canReduceGenerics = false,
        tryReduce = simplify_TypeFunction,
    },
}

local function reduceTypeFunctions(ty: Type): Type
    local inited: Type

    if ty.Kind == "error" or ty.Kind == "never" or ty.Kind == "unknown"
        or ty.Kind == "Unit" or ty.Kind == "Primitive" or ty.Kind == "Singleton"
        or ty.Kind == "Generic" or ty.Kind == "Free"
    then
        inited = ty
    elseif ty.Kind == "PendingExpansion" then
        log(`Trying to reduce '{ typeToString(ty) }'`)

        local typeFunction = typeFunctions[ty.Name]
        local aliasing = typeEnv[ty.Name] or localTypeEnv[ty.Name]

        if typeFunction then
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
        elseif aliasing then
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
                    inited = errorReport(`'{ ty.Name }' expects { #generics } type argument(s), but { #ty.Arguments } were given.`, missingSpan)
                end
            else
                inited = errorReport(`'{ ty.Name }' does not accept type arguments.`, missingSpan)
            end
        else
            inited = errorReport(`Invalid type function '{ ty.Name }'.`, missingSpan)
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

    inited.AliasName = ty.AliasName
    return inited
end

function awn.check(inferred: Type, annotation: Type, span: caw.Span)
    if annotation.Kind == "Error" then
        return
    end

    local normalizedInference = normalize(inferred)
    local normalizedAnnotation = normalize(annotation)

    local subtypeResult = isSubtypeOf(normalizedInference, normalizedAnnotation)

    if not subtypeResult.holds and not subtypeResult.errorSurpressed then
        reportMismatch(inferred, normalizedInference, annotation, normalizedAnnotation, span, subtypeResult)
    end
end

local function dumpResults(state: InferenceState)
    print("")

    for _, k in typeAssociationsOrdered do
        local t = state.currentScope.bindings[k]
        if t then
            print(`{ k }: { t.AliasName or typeToString(reduceTypeFunctions(t)) }`)
        end
    end

    print("")

    for _, k in typeEnvOrdered do
        local a = assert(localTypeEnv[k])
        local gens = typeEnvGenericParameters[a]
        local gensString = ""

        if gens then
            local gensStr = table.create<<string>>(#gens)

            for i, gen in gens do
                gensStr[i] = typeToString(gen)
            end

            gensString = `<{ table.concat(gensStr, ", ") }>`
        end

        print(`type { k }{ gensString } = { typeToString(simplify(reduceTypeFunctions(a)), { Alias = k }) }`)
    end

    print("")
end

export type SolverResult = {
    read typeErrors: { read caw.Diagnostic? },
    read localTypeEnv: { read [string]: Type? },
    read localTypeAssociations: { read [string]: Type? },
}

function awn.run(source: string, expressions: { read caw.Expression }, options: { read LogInference: boolean, read DumpResults: boolean? }): SolverResult
    localTypeEnv = {}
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
            },

            bindings = {},
            variadic = neverType, -- Top-level scope receives no arguments.
            returns = unitType,   -- Top-level scope should not return anything.
            freeTypes = {},
        },
    }

    for _, expr in expressions do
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
        localTypeEnv = localTypeEnv,
        localTypeAssociations = state.currentScope.bindings,
    }
end

awn.normalize = normalize
awn.isSubtypeOf = isSubtypeOf
awn.isSupertypeOf = isSupertypeOf
awn.isExactly = isExactly
awn.isUnknown = isUnknown
awn.isNever = isNever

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
awn.pendingExpansionType = pendingExpansionType
awn.singletonType = singletonType
awn.listType = listType
awn.functionType = functionType
awn.negationType = negationType
awn.unionType = unionType
awn.intersectionType = intersectionType

return table.freeze(awn)
