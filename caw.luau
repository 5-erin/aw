-- caw.luau, detached fron aw.luau on 08/09/2026
-- Parser and interpreter.
local caw = {}

export type Value =
    | LiteralValue
    | {
        read Type: "list",
        read Value: { Value? },
      }
    | {
        read Type: "function",
        read Value:
            | {
                read IsLuau: true,
                read Function: ({ read Value? }) -> Value,
              }
            | {
                read IsLuau: false,
                read Parameters: { string? },
                read Variadic: boolean,
                read Body: Block,
              },
      }
    | {
        read Type: "tuple",
        read Value: { read Value? },
      }

export type LiteralValue =
    | {
        read Type: "Unit",
        read Value: nil,
      }
    | {
        read Type: "nil",
        read Value: nil,
      }
    | {
        read Type: "boolean",
        read Value: boolean,
      }
    | {
        read Type: "number",
        read Value: number,
      }
    | {
        read Type: "string",
        read Value: string,
      }

type Keyword = "nil" | "true" | "false" | "let" | "type" | "function" | "return" | "end" | "if" | "else" | "then"

local symbols = {
    ["("] = true,
    [")"] = true,
    ["{"] = true,
    ["}"] = true,
    ["["] = true,
    ["]"] = true,
    [","] = true,
    [":"] = true,
    ["|"] = true,
    ["&"] = true,
    ["->"] = true,
    ["~"] = true,
    ["..."] = true,
    ["#"] = true,
    ["^"] = true,
    ["+"] = true,
    ["-"] = true,
    ["*"] = true,
    ["/"] = true,
    ["//"] = true,
    [".."] = true,
    ["=="] = true,
    ["~="] = true,
    [">"] = true,
    [">="] = true,
    ["<"] = true,
    ["<="] = true,
    ["="] = true,
    ['"'] = true,
}

local operators = {
    ["#"] = true,
    ["+"] = true,
    ["-"] = true,
    ["*"] = true,
    ["/"] = true,
    ["//"] = true,
    [".."] = true,
    ["=="] = true,
    ["~="] = true,
    [">"] = true,
    [">="] = true,
    ["<"] = true,
    ["<="] = true,
    ["="] = true,
}

type KeywordToken = {
    read Type: "Keyword",
    read Keyword: Keyword,
}

type IdentifierToken = {
    read Type: "Identifier",
    read Identifier: string,
}

type LiteralToken = {
    read Type: "Literal",
    read Literal: LiteralValue,
}

type SymbolToken = {
    read Type: keyof<typeof(symbols)>,
}

type EndOfFileToken = {
    read Type: "EndOfFile",
}

type TokenData =
    | KeywordToken
    | IdentifierToken
    | LiteralToken
    | SymbolToken
    | EndOfFileToken

export type Position = {
    read offset: number,
    read line: number,
    read lineBeginning: number,
}
export type Span = { read start: Position, read stop: Position }

type Token = TokenData & { span: Span }

type ErroneousAnnotation = {
    read Kind: "Error",
}

-- `()`.
type UnitTypeAnnotation = {
    read Kind: "Unit",
}

-- <Identifier>.
type ReferenceAnnotation = {
    read Kind: "Reference",
    read Reference: string,
}

-- `true`, `false`, `"hello"`.
type SingletonTypeAnnotation = {
    read Kind: "Singleton",
    read Value: string | boolean,
}

-- `{ T }`.
type ListTypeAnnotation = {
    read Kind: "List",
    read Read: TypeAnnotation?,
    read Write: TypeAnnotation?,
}

-- `T` in `<T>() -> ()`.
type GenericTypeAnnotation = {
    read Kind: "Generic",
    read Name: string,
}

-- `[<T>](T, U, ...V) -> ()|W`.
type FunctionTypeAnnotation = {
    read Kind: "Function",
    read Generics: { read TypeAnnotation? },
    read Parameters: { read TypeAnnotation? },
    read Variadic: TypeAnnotation?,
    read Returns: TypeAnnotation,
}

-- `T<U>`.
type AliasInstantiationTypeAnnotation = {
    read Kind: "AliasInstantiation",
    read Name: string,
    read Arguments: { read TypeAnnotation? },
}

-- `~T`.
type NegationTypeAnnotation = {
    read Kind: "Negation",
    read Negated: TypeAnnotation,
}

-- `T | U`.
type UnionTypeAnnotation = {
    read Kind: "Union",
    read Components: { read TypeAnnotation? },
}

-- `T & U`.
type IntersectionTypeAnnotation = {
    read Kind: "Intersection",
    read Components: { read TypeAnnotation? },
}

type TypeAnnotationData = 
    | ErroneousAnnotation
    | UnitTypeAnnotation
    | ReferenceAnnotation
    | ListTypeAnnotation
    | SingletonTypeAnnotation
    | GenericTypeAnnotation
    | FunctionTypeAnnotation
    | AliasInstantiationTypeAnnotation
    | NegationTypeAnnotation
    | UnionTypeAnnotation
    | IntersectionTypeAnnotation

type TypeAnnotationShared = { read span: Span }

export type TypeAnnotation = TypeAnnotationData & TypeAnnotationShared

type FunctionParameter = {
    read Name: string,
    read Annotation: TypeAnnotation?,
}

type FunctionVariadicParameter = {
    read Present: boolean,
    read Annotation: TypeAnnotation?,
}

type ExpressionData =
    -- `let x [: T] [ = y]`.
    | {
        read Type: "Declaration",
        read Declaration: {
            read Name: string,
            read Value: Expression?,
            read Annotation: TypeAnnotation?,
        },
      }
    -- `1`, `nil`, `"hello"`.
    | {
        read Type: "Constant",
        read Constant: LiteralValue,
      }
    -- `x`.
    | {
        read Type: "Reference",
        read Reference: string,
      }
    -- `f(x, y)`.
    | {
        read Type: "Call",
        read Call: {
            read Subject: Expression,
            read Arguments: { read Expression },
        },
      }
    -- `x (op) y`.
    | {
        read Type: "BinaryOperation",
        read Operator: keyof<typeof(operators)>,
        read Left: Expression,
        read Right: Expression,
      }
    -- `(op) x`.
    | {
        read Type: "UnaryOperation",
        read Operator: "-" | "#",
        read Operand: Expression,
      }
    -- `x[y]`.
    | {
        read Type: "ReadIndex",
        read List: Expression,
        read Index: Expression,
      }
    -- `x[y] = z`.
    | {
        read Type: "WriteIndex",
        read List: Expression,
        read Index: Expression,
        read Value: Expression,
      }
    -- `function [f][<T, U>](x, y [: V], ... [: W])[: T] ... end`.
    | {
        read Type: "Function",
        read Function: {
            read Name: string?,
            read Generics: { read TypeAnnotation },
            read Parameters: { read FunctionParameter },
            read Variadic: FunctionVariadicParameter,
            read ReturnAnnotation: TypeAnnotation?,
            read Body: { Expression },
        },
      }
    -- `return [x]`.
    | {
        read Type: "Return",
        read Return: Expression?,
      }
    -- `{ ... }`.
    | {
        read Type: "List",
        read List: { read Expression },
      }
    -- `...`.
    | {
        read Type: "VariadicArguments",
      }
    -- `...[x]`.
    | {
        read Type: "VariadicSelection",
        read Selection: Expression,
      }
    -- `#...`.
    | {
        read Type: "VariadicLength",
      }
    -- `if x then ... [else ...] end`.
    | {
        read Type: "IfCondition",
        read Condition: Expression,
        read IfBody: Block,
        read ElseBody: Block?,
      }
    -- `type x = T`.
    | {
        read Type: "TypeAliasDeclaration",
        read Name: string,
        read Generics: { read TypeAnnotation },
        read Value: TypeAnnotation,
      }
    | {
        read Type: "InvalidSyntax",
        read Token: string,
      }

export type Expression = ExpressionData & { span: Span }
export type Block = { read Expression }

export type Diagnostic = {
    read message: string,
    read span: Span,
}

export type ParseResult = {
    read errors: { read Diagnostic },
    read root: Block,
}

local keywords: { read [string]: Keyword? } = {
    ["nil"] = "nil",
    ["true"] = "true",
    ["false"] = "false",
    let = "let",
    type = "type",
    ["function"] = "function",
    ["return"] = "return",
    ["if"] = "if",
    ["else"] = "else",
    ["then"] = "then",
    ["end"] = "end",
}

local function unreachable(x: never): never
    error(`Unexpected branch with value '{ x }' ({ typeof(x) }), this is an internal error.`)
end

local function nextCharacter(str: string, position: number): (string, number)
    if position > #str then
        return "", position + 1
    end

    local c = string.sub(str, position, position)
    position += 1

    while not utf8.len(c) or utf8.len(c) == 0 and position < #str do
        c ..= string.sub(str, position, position)
        position += 1
    end

    return c, position
end

local function isWhitespace(c: string)
    return c == " " or c == "\t" or c == "\r" or c == "\n"
end

local function isEof(c: string)
    return c == ""
end

local function nextToken(state: ParseState): Token
    local token = ""
    local c = nextCharacter(state.Program, state.Position.offset)

    while isWhitespace(c) and not isEof(c) do
        local next, pos = nextCharacter(state.Program, state.Position.offset)

        if next == "\n" then
            state.Position = table.freeze({
                offset = state.Position.offset,
                line = state.Position.line + 1,
                lineBeginning = state.Position.offset + 1,
            })
        end

        if isWhitespace(next) and not isEof(next) then
            state.Position = table.freeze({
                offset = pos,
                line = state.Position.line,
                lineBeginning = state.Position.lineBeginning,
            })
        end

        c = next
    end

    local start = state.Position
    local stop = start

    local function tk(t: TokenData): Token
        local tok: Token = t :: Token
        tok.span = { start = start, stop = stop }

        return tok
    end

    local pos
    c, pos = nextCharacter(state.Program, state.Position.offset)
    state.Position = table.freeze({
        offset = pos,
        line = state.Position.line,
        lineBeginning = state.Position.lineBeginning,
    })

    while not isWhitespace(c) and not isEof(c) do
        token ..= c

        local next = string.sub(state.Program, state.Position.offset, state.Position.offset)

        if token == "-" and next == "-" then
            repeat
                c, pos = nextCharacter(state.Program, state.Position.offset)

                state.Position = table.freeze({
                    offset = pos,
                    line = state.Position.line + 1,
                    lineBeginning = state.Position.lineBeginning
                })
            until c == "\n" or isEof(c)

            state.Position = table.freeze({
                offset = pos,
                line = state.Position.line + 1,
                lineBeginning = pos,
            })
            return nextToken(state)
        end

        if symbols[token :: any] and not symbols[token .. next :: any] then -- TODO luau cast.
            break
        end

        if symbols[next :: any] and not symbols[c .. next :: any] then
            break
        end

        c, pos = next, state.Position.offset + 1
        state.Position = table.freeze({
            offset = pos,
            line = state.Position.line,
            lineBeginning = state.Position.lineBeginning,
        })
    end

    stop = state.Position

    if c == "\n" then
        state.Position = table.freeze({
            offset = pos,
            line = state.Position.line + 1,
            lineBeginning = pos,
        })
    end

    if tonumber((nextCharacter(token, 1))) then
        local literal = tonumber(token)

        if not literal then
            error(`Invalid identifier '{ token }'.`)
        end

        return tk{
            Type = "Literal",
            Literal = {
                Type = "number" :: "number", -- TODO luau cast
                Value = literal,
            },
        }
    elseif token == '"' then
        local strlit = ""
        local nextC = ""
        nextC, pos = nextCharacter(state.Program, state.Position.offset)
        state.Position = table.freeze({
            offset = pos,
            line = state.Position.line,
            lineBeginning = state.Position.lineBeginning,
        })

        while nextC ~= '"' do
            if isEof(nextC) then
                state.Report("Incomplete string", { span = { start = start, stop = table.clone(state.Position) } })
                return tk{
                    Type = "EndOfFile",
                }
            end

            strlit ..= nextC
            nextC, pos = nextCharacter(state.Program, state.Position.offset)
            state.Position = table.freeze({
                offset = pos,
                line = state.Position.line,
                lineBeginning = state.Position.lineBeginning,
            })
        end

        stop = table.clone(state.Position)
        return tk{
            Type = "Literal",
            Literal = {
                Type = "string" :: "string",
                Value = strlit,
            },
        }
    elseif symbols[token :: any] then -- TODO luau cast.
        return tk{
            Type = token :: keyof<typeof(symbols)>
        }
    elseif string.match(nextCharacter(token, 1), "%a") or (string.byte(nextCharacter(token, 1)) and string.byte(nextCharacter(token, 1)) > 127) then
        if keywords[token] then
            return tk{
                Type = "Keyword",
                Keyword = token :: Keyword,
            }
        else
            return tk{
                Type = "Identifier",
                Identifier = token,
            }
        end
    end

    if #token > 0 then
        state.Report(`Invalid syntax '{ token }'`, { span = { start = start, stop = table.clone(state.Position) } })
    end

    return tk{
        Type = "EndOfFile",
    }
end

local function peekNextToken(state: ParseState): (Token, () -> ())
    local peekState = table.clone(state)
    peekState.Position = table.clone(peekState.Position)

    return nextToken(peekState), function()
        state.Position = peekState.Position
    end
end

local function tokenToString(tk: Token): string
    if tk.Type == "Keyword" then
        return tk.Keyword
    elseif tk.Type == "Identifier" then
        return tk.Identifier
    elseif tk.Type == "Literal" then
        return tostring(tk.Literal.Value)
    else
        return tk.Type
    end
end

local function consumeOptionalComma(state: ParseState)
    local next, consume = peekNextToken(state)

    if next.Type == "," then
        consume()
    end
end

type ParseState = {
    Program: string,
    Position: Position,
    FunctionDepth: number,
    FunctionHasVariadic: boolean,
    Report: (string, { read span: Span }) -> (),
}

local function ex(expr: ExpressionData, t: { read span: Span }): Expression
    local x: Expression = expr :: Expression
    x.span = table.clone(t.span)

    return x
end

local function invalidExpr(state: ParseState, at: { read span: Span }, msg: string): Expression
    state.Report(msg, at)

    return ex({
        Type = "InvalidSyntax",
        Token = msg,
    }, at)
end

local parseTypeAnnotation
local maybeCombineWithTypeOperator

local function between(start: Span, stop: Span): Span
    return { start = start.start, stop = stop.stop }
end

local function parseBinaryTypeOperator(state: ParseState, left: TypeAnnotation, opTk: Token): TypeAnnotation
    local right = parseTypeAnnotation(state)
    local combined: TypeAnnotation = {
        -- TODO luau cast.
        Kind = if opTk.Type == "|" then "Union" :: "Union" else "Intersection" :: "Union",
        Components = { left, right },
        span = between(left.span, right.span)
    }

    return maybeCombineWithTypeOperator(state, combined)
end

function maybeCombineWithTypeOperator(state: ParseState, left: TypeAnnotation): TypeAnnotation
    local maybeOperator, consumeOperator = peekNextToken(state)

    if maybeOperator.Type == "|" or maybeOperator.Type == "&" then
        consumeOperator()
        return parseBinaryTypeOperator(state, left, maybeOperator)
    else
        return left
    end
end

local function parseGenericParameterList(state: ParseState): { read TypeAnnotation }
    local maybeCloser, consumeCloser = peekNextToken(state)
    local gens: { TypeAnnotation } = {}

    while maybeCloser.Type ~= ">" do
        local gen = nextToken(state)

        if gen.Type ~= "Identifier" then
            state.Report(`Expected generic name, got '{ tokenToString(gen) }' instead.`, gen)
            break
        end

        table.insert(gens, { Kind = "Generic" :: "Generic", Name = gen.Identifier, span = gen.span })

        consumeOptionalComma(state)
        maybeCloser, consumeCloser = peekNextToken(state)
    end

    consumeCloser()
    return gens
end

function parseTypeAnnotation(state: ParseState, shallow: boolean?, allowVariadic: boolean?): TypeAnnotation
    local function tya(data: TypeAnnotationData, span: Span): TypeAnnotation
        local ty: any = data
        ty.span = span
        return ty
    end

    local annotation = nextToken(state)
    local ty = tya({ Kind = "Error" }, annotation.span)

    if annotation.Type == "Identifier" then
        local maybeInstantiation, consumeOpenInstantion = peekNextToken(state)

        if maybeInstantiation.Type == "<" then
            consumeOpenInstantion()

            local closeInstantiation, consumeCloseInstantiation = peekNextToken(state)
            local typeArguments: { TypeAnnotation? } = {}

            while closeInstantiation.Type ~= ">" do
                if closeInstantiation.Type == "EndOfFile" then
                    state.Report(`Expected '>', but reached end-of-file.`, closeInstantiation)
                    break
                end

                table.insert(typeArguments, parseTypeAnnotation(state))

                consumeOptionalComma(state)
                closeInstantiation, consumeCloseInstantiation = peekNextToken(state)
            end

            consumeCloseInstantiation()

            ty = tya({
                Kind = "AliasInstantiation",
                Name = annotation.Identifier,
                Arguments = typeArguments,
            }, between(annotation.span, closeInstantiation.span))
        else
            ty = tya({
                Kind = "Reference",
                Reference = annotation.Identifier,
            }, annotation.span)
        end
    elseif annotation.Type == "Keyword" then
        if annotation.Keyword == "nil" then
            ty = tya({
                -- TODO luau cast
                Kind = "Reference" :: "Reference",
                Reference = "nil",
            }, annotation.span)

        elseif annotation.Keyword == "true" or annotation.Keyword == "false" then
            ty = tya({
                Kind = "Singleton",
                Value = annotation.Keyword == "true",
            }, annotation.span)

        else
            state.Report(`Invalid annotation keyword '{ annotation.Keyword }'.`, annotation)
        end
    elseif annotation.Type == "Literal" then
        if annotation.Literal.Type == "string" or annotation.Literal.Type == "boolean" then
            ty = tya({
                Kind = "Singleton",
                Value = annotation.Literal.Value,
            }, annotation.span)

        else
            state.Report(`{ annotation.Literal.Type } singletons are not supported.`, annotation)
        end
    elseif annotation.Type == "~" then
        ty = tya({
            Kind = "Negation",
            Negated = parseTypeAnnotation(state, true),
        }, annotation.span)

    elseif annotation.Type == "<" then
        local gens = parseGenericParameterList(state)
        local next = peekNextToken(state)
        local func = parseTypeAnnotation(state)

        if func.Kind == "Function" then
            ty = tya({
                Kind = "Function",
                Generics = gens,
                Parameters = func.Parameters,
                Variadic = func.Variadic,
                Returns = func.Returns,
            }, between(annotation.span, func.span))
        else
           state.Report(`Expected function type to follow generic parameter list, got { func.Kind } instead.`, next)
        end

    elseif annotation.Type == "(" then
        local params: { TypeAnnotation? } = {}
        local variadic = nil
        local definitelyFunction = false
        local parens, consumeParens = peekNextToken(state)

        while parens.Type ~= ")" do
            if parens.Type == "EndOfFile" or parens.Type == "->" or parens.Type == "=" then
                state.Report(`Expected ')', got '{ tokenToString(parens) }' instead.`, parens)

                return tya({
                    Kind = "Function",
                    Generics = {},
                    Parameters = params,
                    Variadic = variadic,
                    Returns = tya({ Kind = "Unit" }, annotation.span)
                }, between(annotation.span, parens.span))
            end

            if parens.Type == "..." then
                definitelyFunction = true
                consumeParens()
                variadic = parseTypeAnnotation(state) -- `T` of `...T`.

                parens, consumeParens = peekNextToken(state)
                continue -- Must be at the end of the parameter list.
            else
                local param = parseTypeAnnotation(state, nil, true)
                table.insert(params, param)
            end

            parens, consumeParens = peekNextToken(state)

            if parens.Type == "," then
                definitelyFunction = true
                consumeParens()
                parens, consumeParens = peekNextToken(state)
            end
        end

        consumeParens()
        local maybeArrow, consumeArrow = peekNextToken(state)

        if maybeArrow.Type == "->" then
            consumeArrow()

            local returns = parseTypeAnnotation(state)
            ty = tya({
                Kind = "Function",
                Generics = {},
                Parameters = params,
                Variadic = variadic,
                Returns = returns,
            }, between(annotation.span, returns.span))
        -- `(T, U)` is not a valid annotation,
        elseif definitelyFunction then
            state.Report(`Expected '->' for function type, got '{ tokenToString(maybeArrow) }' instead.`, maybeArrow)
        -- ... but `(T)` is.
        else
            ty = params[1] or tya({ Kind = "Unit" }, annotation.span)
        end
    elseif annotation.Type == "{" then
        local readTy
        local writeTy
        local hadAccessToken = false

        local maybeAccessToken, consumeAccessToken = peekNextToken(state)
        if maybeAccessToken.Type == "Identifier" then
            if maybeAccessToken.Identifier == "read" then
                hadAccessToken = true
                consumeAccessToken()
                readTy = parseTypeAnnotation(state)

                local maybeComma, consumeComma = peekNextToken(state)
                if maybeComma.Type == "," then
                    consumeComma()
                    local write = nextToken(state)

                    if write.Type ~= "Identifier" or write.Identifier ~= "write" then
                        state.Report(`Expected 'write' after comma following the list's read type, got { tokenToString(write) }.`, write)
                    end

                    writeTy = parseTypeAnnotation(state)
                end

            elseif maybeAccessToken.Identifier == "write" then
                hadAccessToken = true
                consumeAccessToken()
                writeTy = parseTypeAnnotation(state)

                local maybeComma, consumeComma = peekNextToken(state)
                if maybeComma.Type == "," then
                    consumeComma()
                    state.Report(`Unexpected ','. If you want to have different read and write types, then please have the read type before the write type.`, maybeComma)

                    -- Assuming it's `{ write T, read U }`...
                    -- Eat the `read`.
                    nextToken(state)
                    -- Eat the `U`.
                    parseTypeAnnotation(state)
                end
            end
        end

        if not hadAccessToken then
            local itemsTy = parseTypeAnnotation(state)
            readTy, writeTy = itemsTy, itemsTy
        end

        local closeCurly = nextToken(state)

        if closeCurly.Type ~= "}" then
            state.Report(`Expected '}', got '{ tokenToString(closeCurly) }'.`, closeCurly)
        end

        ty = tya({
            Kind = "List",
            Read = readTy,
            Write = writeTy,
        }, between(annotation.span, closeCurly.span))
    else
        state.Report(`Expected annotation, got '{ tokenToString(annotation) }'.`, annotation)
    end

    -- `T -> U` shorthand for `(T) -> U`
    local maybeArrow, consumeArrow = peekNextToken(state)
    if maybeArrow.Type == "->" then
        consumeArrow()

        local returns = parseTypeAnnotation(state)
        ty = tya({
            Kind = "Function",
            Generics = {},
            Parameters = { ty },
            Variadic = nil,
            Returns = returns,
        }, between(annotation.span, returns.span))
    end

    if shallow then
        return ty
    else
        return maybeCombineWithTypeOperator(state, ty, annotation.span)
    end
end

local function maybeParseTypeAnnotation(state: ParseState): TypeAnnotation?
    local maybeColon, consumeColon = peekNextToken(state)

    if maybeColon.Type == ":" then
        consumeColon()
        return parseTypeAnnotation(state)
    end

    return nil
end

local parseExpression

local function parseBody(state: ParseState, stopAtElse: boolean?): ({ Expression }, Token)
    local body: { Expression } = {}
    local endTk, consumeEnd = peekNextToken(state)

    while endTk.Type ~= "Keyword" or (endTk.Keyword ~= "end" and (not stopAtElse or endTk.Keyword ~= "else")) do
        if endTk.Type == "EndOfFile" then
            state.Report(`Unexpected end-of-file before function 'end'.`, endTk)
            break
        end

        local expr = parseExpression(state)
        if not expr then
            break
        end

        table.insert(body, expr)
        endTk, consumeEnd = peekNextToken(state)
    end

    consumeEnd()
    return body, endTk
end

local function getOperatorPrecedence(operatorTk: SymbolToken)
    local precedences: { [string]: number? } = {
        ["="] = 1,
        [".."] = 1,
        ["+"] = 1,
        ["-"] = 1,
        ["*"] = 2,
        ["/"] = 2,
        ["//"] = 2,
    }

    return precedences[operatorTk.Type] or 0
end

local maybeCombineWithBinaryOperation

local function parseBinaryOperation(state: ParseState, left: Expression, opTk: SymbolToken, prevPrecedence: number?): Expression
    if opTk.Type == "=" and left.Type ~= "Reference" then
        state.Report(`Mutation operator expects LHS to be a reference, got a { left.Type } instead.`, left)
    end

    local precedence = getOperatorPrecedence(opTk)
    local right = parseExpression(state, precedence + 1) or invalidExpr(state, opTk, `Got end-of-file trying to parse '{ opTk.Type }' expression.`)

    local op = ex({
        Type = "BinaryOperation",
        Operator = opTk.Type :: any,
        Left = left,
        Right = right,
    }, { span = { start = left.span.start, stop = right.span.stop } })

    return maybeCombineWithBinaryOperation(state, op, prevPrecedence)
end

function maybeCombineWithBinaryOperation(state: ParseState, left: Expression, precedence: number?)
    if precedence == math.huge then
        return left
    end

    local maybeOperator, consumeOperator = peekNextToken(state)

    if operators[maybeOperator.Type :: any] and getOperatorPrecedence(maybeOperator :: any) >= (precedence or 0) then
        consumeOperator()
        return parseBinaryOperation(state, left, maybeOperator :: any, precedence)
    else
        return left
    end
end

local function parseCall(state: ParseState, subject: Expression): Expression
    local maybeParens, consumeParens = peekNextToken(state)
    local args: { Expression } = {}

    while maybeParens.Type ~= ")" do
        local arg = parseExpression(state)
        if not arg then
            return invalidExpr(state, maybeParens, `Got end-of-file trying to parse function argument.`)
        end

        table.insert(args, arg)
        maybeParens, consumeParens = peekNextToken(state)
    end

    consumeParens()

    return ex({
        Type = "Call",
        Call = {
            Subject = subject,
            Arguments = args,
        },
    }, { span = { start = subject.span.start, stop = state.Position } })
end

local function parsePostExpression(state: ParseState, primary: Expression, precedence: number?): Expression
    local expr = primary

    local after, consumeAfter = peekNextToken(state)

    if after.Type == "(" then
        consumeAfter()
        expr = parsePostExpression(state, parseCall(state, primary), precedence)
    elseif after.Type == "[" then
        consumeAfter()

        local index = parseExpression(state) or invalidExpr(state, after, `Reached end-of-file trying to parse index expression.`)
        local closeBrackets = nextToken(state)

        if closeBrackets.Type ~= "]" then
            return invalidExpr(state, index, `Expected closing square brackets after index, got end-of-file.`)
        end

        local maybeEqualsTk, consumeEquals = peekNextToken(state)

        if maybeEqualsTk.Type == "=" then
            consumeEquals()

            local value = parseExpression(state) or invalidExpr(state, maybeEqualsTk, `Reached end-of-file trying to parse index assignment.`)
            expr = ex({
                Type = "WriteIndex",
                List = expr,
                Index = index,
                Value = value,
            }, { span = { start = expr.span.start, stop = value.span.stop } })
        else
            expr = ex({
                Type = "ReadIndex",
                List = expr,
                Index = index,
            }, { span = { start = expr.span.start, stop = closeBrackets.span.stop } })
        end
    end

    return maybeCombineWithBinaryOperation(state, expr, precedence)
end

local function parseFunction(state: ParseState, token: Token): Expression
    local gens = {}
    local name = nil
    local openParenTk = nextToken(state)

    if openParenTk.Type == "Identifier" then
        name = openParenTk.Identifier
        openParenTk = nextToken(state)
    end

    if openParenTk.Type == "<" then
        gens = parseGenericParameterList(state)
        openParenTk = nextToken(state)
    end

    if openParenTk.Type ~= "(" then
        return invalidExpr(state, openParenTk, `Expected opening parentheses after function prefix, got '{ tokenToString(openParenTk) }'.`)
    end

    local parameters: { { read Name: string, read Annotation: TypeAnnotation? } } = {}
    local paramsPresent = {}
    local variadic: FunctionVariadicParameter = {
        Present = false,
    }
    local paramTk = nextToken(state)

    while paramTk.Type ~= ")" do
        if paramTk.Type == "Identifier" then
            if paramsPresent[paramTk.Identifier] then
                state.Report(`Duplicate parameter '{ paramTk.Identifier }'.`, paramTk)
            end

            table.insert(parameters, {
                Name = paramTk.Identifier,
                Annotation = maybeParseTypeAnnotation(state),
            })
            paramsPresent[paramTk.Identifier] = true

            consumeOptionalComma(state)
            paramTk = nextToken(state)
        elseif paramTk.Type == "..." then
            variadic = {
                Present = true,
                Annotation = maybeParseTypeAnnotation(state),
            }

            local closeParen = nextToken(state)

            if closeParen.Type ~= ")" then
                return invalidExpr(state, closeParen, `Expected closing parentheses after ellipsis in function parameter list, got '{ tokenToString(closeParen) }' instead.`)
            end

            break
        else
            state.Report(`Expected function parameter name, got '{ tokenToString(paramTk) }'.`, paramTk)
            break
        end
    end

    local returnTypeAnnotation = nil
    local maybeColon, consumeColon = peekNextToken(state)

    if maybeColon.Type == ":" then
        consumeColon()
        returnTypeAnnotation = parseTypeAnnotation(state)
    end

    local hadVariadic = state.FunctionHasVariadic

    state.FunctionHasVariadic = variadic.Present
    state.FunctionDepth += 1

    local body, endTk = parseBody(state)

    state.FunctionDepth -= 1
    state.FunctionHasVariadic = hadVariadic

    return ex({
        Type = "Function",
        Function = {
            Name = name,
            Generics = gens,
            Parameters = parameters,
            Variadic = variadic,
            ReturnAnnotation = returnTypeAnnotation,
            Body = body,
        },
    }, { span = { start = token.span.start, stop = endTk.span.stop } })
end

function parseExpression(state: ParseState, precedence: number?): Expression?
    local token = nextToken(state)
    local primary

    if token.Type == "Keyword" then
        if token.Keyword == "let" then
            local nameTk = nextToken(state)
            local name = "*error*"
            local annotation = nil

            if nameTk.Type == "Identifier" then
                name = nameTk.Identifier
                annotation = maybeParseTypeAnnotation(state)
            else
                state.Report(`Expected an identifier, got '{ tokenToString(nameTk) }'.`, nameTk)

                return ex({
                    Type = "InvalidSyntax",
                    Token = nameTk.Type,
                }, nameTk)
            end

            local value = nil
            local maybeEqualsTk, consumeEquals = peekNextToken(state)

            if maybeEqualsTk.Type == "=" then
                consumeEquals()
                value = parseExpression(state) or invalidExpr(state, maybeEqualsTk, `Got end-of-file trying to parse declaration.`)
            end

            primary = ex({
                Type = "Declaration",
                Declaration = {
                    Name = name,
                    Value = value,
                    Annotation = annotation,
                },
            }, { span = { start = token.span.start, stop = if value then value.span.stop else nameTk.span.stop } })
        elseif token.Keyword == "type" then
            local name = nextToken(state)

            if name.Type ~= "Identifier" then
                return invalidExpr(state, name, `Expected identifier after 'type', got '{ tokenToString(name) }' instead.`)
            end

            local generics: { read TypeAnnotation } = {}
            local equalsOrGenericList = nextToken(state)

            if equalsOrGenericList.Type == "<" then
                generics = parseGenericParameterList(state)

                local equals = nextToken(state)

                if equals.Type ~= "=" then
                    invalidExpr(state, equals, `Expected '=' after generic parameter list, got '{ tokenToString(equals) }' instead.`)
                end
            elseif equalsOrGenericList.Type ~= "=" then
                return invalidExpr(state, equalsOrGenericList, `Expected '=' or '<' after type alias name, got '{ tokenToString(equalsOrGenericList) }' instead.`)
            end

            local ty = parseTypeAnnotation(state)

            return ex({
                Type = "TypeAliasDeclaration",
                Name = name.Identifier,
                Generics = generics,
                Value = ty,
            }, { span = { start = token.span.start, stop = ty.span.stop } })
        elseif token.Keyword == "nil" then
            primary = ex({
                Type = "Constant",
                Constant = { Type = "nil" },
            }, token)
        elseif token.Keyword == "true" or token.Keyword == "false" then
            primary = ex({
                Type = "Constant",
                Constant = { Type = "boolean", Value = token.Keyword == "true" }
            }, token)
        elseif token.Keyword == "function" then
            primary = parseFunction(state, token)
        elseif token.Keyword == "return" then
            if state.FunctionDepth == 0 then
                return invalidExpr(state, token, "Cannot 'return' outside of functions.")
            else
                -- TODO not consuming it?
                local nextTk, _ = peekNextToken(state)
                local expr = if nextTk.Type == "Keyword" and nextTk.Keyword == "end" then nil else parseExpression(state)

                return ex({
                    Type = "Return",
                    Return = expr,
                }, { span = { start = token.span.start, stop = if expr then expr.span.stop else token.span.stop } })
            end
        elseif token.Keyword == "end" then
            state.Report(`Unexpected 'end'.`, token)

            return ex({
                Type = "InvalidSyntax",
                Token = token.Keyword,
            }, token)
        elseif token.Keyword == "if" then
            local condition = parseExpression(state) or invalidExpr(state, token, "Reached end-of-file trying to parse 'if' condition.")
            local thenTk = nextToken(state)

            if thenTk.Type ~= "Keyword" or thenTk.Keyword ~= "then" then
                return invalidExpr(state, thenTk, `Expected 'then' keyword following condition, got '{ tokenToString(thenTk) }'.`)
            end

            local ifBody, endTk = parseBody(state, true)
            local elseBody = nil

            if endTk.Type == "Keyword" and endTk.Keyword == "else" then
                elseBody, endTk = parseBody(state)
            end

            primary = ex({
                Type = "IfCondition",
                Condition = condition,
                IfBody = ifBody,
                ElseBody = elseBody,
            }, { span = { start = token.span.start, stop = endTk.span.stop } })
        elseif token.Keyword == "then" or token.Keyword == "else" then
            return invalidExpr(state, token, `Unexpected '{ token.Keyword }' keyword.`)
        else
            unreachable(token.Keyword)
            error(`Unreachable.`)
        end
    elseif token.Type == "Identifier" then
        primary = ex({
            Type = "Reference",
            Reference = token.Identifier,
        }, token)

    elseif token.Type == "Literal" then
        primary = ex({
            Type = "Constant",
            Constant = token.Literal,
        }, token)

    elseif token.Type == "," then
        -- TODO check
        state.Position = table.freeze({
            offset = state.Position.offset + 1,
            line = state.Position.line,
            lineBeginning = state.Position.lineBeginning,
        })
        return parseExpression(state)

    elseif operators[token.Type] then
        if token.Type == "-" or token.Type == "#" then
            local inner: Expression

            local nextTk, consumeNext = peekNextToken(state)

            if nextTk.Type == "..." then
                if token.Type == "#" then
                    consumeNext()

                    if not state.FunctionHasVariadic then
                        state.Report(`Enclosing function does not take variadic arguments.`, { span = { start = token.span.start, stop = nextTk.span.stop }})
                    end

                    return ex({
                        Type = "VariadicLength",
                    }, token)
                end
            else
                inner = parseExpression(state, math.huge) or invalidExpr(state, nextTk, `Got end-of-file parsing '{ tokenToString(token) }' expression.`)
            end

            primary = ex({
                Type = "UnaryOperation",
                Operator = token.Type,
                Operand = inner,
            }, token)
        else
            state.Report(`Unexpected '{ token.Type }' operator.`, token)

            return ex({
                Type = "InvalidSyntax",
                Token = token.Type,
            }, token)
        end
    elseif token.Type == "{" then
        local items: { Expression } = {}
        local itemTk, consumeClosingParentheses = peekNextToken(state)

        while itemTk.Type ~= "}" do
            local item = parseExpression(state)

            if item then
                table.insert(items, item)
            else
                return invalidExpr(state, itemTk, `Reached end-of-file parsing list items.`)
            end

            consumeOptionalComma(state)
            itemTk, consumeClosingParentheses = peekNextToken(state)
        end

        consumeClosingParentheses()

        primary = ex({
            Type = "List",
            List = items,
        }, { span = { start = token.span.start, stop = table.clone(state.Position) } })

    elseif token.Type == "..." then
        if not state.FunctionHasVariadic then
            state.Report(`Enclosing function does not take variadic arguments`, token)
        end

        local selectorTk, consumeSelector = peekNextToken(state)

        if selectorTk.Type == "[" then
            consumeSelector()

            local selector = parseExpression(state) or invalidExpr(state, selectorTk, `Reached end-of-file parsing variadic argument selector.`)
            local closingTk = nextToken(state)

            if closingTk.Type ~= "]" then
                state.Report(`Expected closing square brackets for variadic argument selector, got '{ tokenToString(closingTk) }' instead.`, closingTk)
            end

            primary = maybeCombineWithBinaryOperation(state, ex({
                Type = "VariadicSelection",
                Selection = selector,
            }, token), precedence)
        else
            primary = ex({
                Type = "VariadicArguments",
            }, token)
        end
    elseif token.Type == "(" then
        local maybeClosingParentheses, consumeCloseParentheses = peekNextToken(state)

        if maybeClosingParentheses.Type == ")" then
            consumeCloseParentheses()
            primary = ex({ Type = "Constant", Constant = { Type = "Unit" } }, { span = { start = token.span.start, stop = maybeClosingParentheses.span.stop } })
        else
            local inner = parseExpression(state)
            local closeParentheses = nextToken(state)

            if (not inner or inner.Type ~= "InvalidSyntax") and closeParentheses.Type ~= ")" then
                state.Report(`Expected closing parentheses, got '{ tokenToString(closeParentheses) }'`, closeParentheses)
            end

            primary = inner
        end

    elseif token.Type == "EndOfFile" then
        return nil
    else
        state.Report(`Unexpected '{ tokenToString(token) }'.`, token)

        return ex({
            Type = "InvalidSyntax",
            Token = token.Type,
        }, token)
    end

    if primary then
        return parsePostExpression(state, primary, precedence)
    else
        return nil
    end
end

function caw.parse(program: string): ParseResult
    local errors: { Diagnostic } = {}
    local state: ParseState = {
        Program = program,
        Position = {
            offset = 1,
            line = 1,
            lineBeginning = 1,
        },
        FunctionDepth = 0,
        FunctionHasVariadic = false,
        Report = function(message, on)
            table.insert(errors, {
                message = message,
                span = on.span
            })
        end,
    }

    -- TODO luau extraneous annotation
    local root: { Expression } = {}
    local tk = peekNextToken(state)

    while tk.Type ~= "EndOfFile" do
        local expr = parseExpression(state)
        assert(expr)

        table.insert(root, expr)
        tk = peekNextToken(state)
    end

    return { errors = errors, root = root }
end

local function makeLuauFuncValue(fn: ({ read Value? }) -> Value): Value
    return {
        Type = "function",
        Value = {
            IsLuau = true,
            Function = fn,
        },
    }
end

function caw.valueToString(v: Value)
    if v.Type == "function" then
        return "function"
    elseif v.Type == "list" then
        local items = table.create<<string>>(#v.Value)

        for i, v in v.Value do
            items[i] = caw.valueToString(v)
        end

        return `\{ { table.concat(items, ", ") } \}`
    elseif v.Type == "Tuple" then
        local items = table.create<<string>>(#v.Value)

        for i, v in v.Value do
            items[i] = caw.valueToString(v)
        end

        return `\[ { table.concat(items, ", ") } \]`
    elseif v.Type == "Unit" then
        return "()"
    else
        return tostring(if v.Type == "Function" then "function" else v.Value)
    end
end

local function unitValue(): Value
    return { Type = "Unit" }
end

local function nilValue(): Value
    return { Type = "nil" }
end

local function booleanValue(b): Value
    return { Type = "boolean", Value = b }
end

local function numberValue(n): Value
    return { Type = "number", Value = n }
end

local function stringValue(s): Value
    return { Type = "string", Value = s }
end

local env: { [string]: Value? } = {
    print = makeLuauFuncValue(function(args)
        local str = ""

        for _, a in args do
            str ..= caw.valueToString(a) .. " "
        end

        str = string.sub(str, 1, #str - 1)
        print(str)

        return unitValue()
    end),

    typeof = makeLuauFuncValue(function(args)
        assert(#args == 1, `'typeof' requires 1 argument.`)

        return stringValue(args[1].Type)
    end),

    tostring = makeLuauFuncValue(function(args)
        assert(#args == 1, `'tostring' requires 1 argument.`)

        return stringValue(caw.valueToString(args[1]))
    end),

    tonumber = makeLuauFuncValue(function(args)
        assert(#args == 1, `'tonumber' requires 1 argument.`)

        local v = args[1]
        assert(v.Type == "number" or v.Type == "string", `'tonumber' requires a string or number argument, got { v.Type } instead.`)

        local n = tonumber(v.Value)

        if n then
            return numberValue(n)
        else
            return nilValue()
        end
    end),

    list_clear = makeLuauFuncValue(function(args)
        assert(#args == 3, `'list_clear' requires 3 arguments.`)

        local l = args[1]
        assert(l.Type == "list", `'list_clear' expects a list as the first argument.`)

        local n = args[2]
        assert(n.Type == "number", `'list_clear' expects a number as the second argument.`)

        local init = args[3]

        table.clear(l.Value)

        for i = 1, n.Value do
            l.Value[i] = init
        end

        return unitValue()
    end),
}

type CallFrame = {
    read VariadicArguments: { read Value },
}

type Scope = { [string]: Value? }

local callFrames: { CallFrame } = {}
local scopes: { Scope } = { env }
local runUnprotected

local function evaluate(expr: Expression): Value
    assert(expr.Type ~= "InvalidSyntax")

    local function fail(msg): never
        error(`{ caw.positionToString(expr.span.start) }: { msg }`)
    end

    if expr.Type == "Declaration" then
        local name = expr.Declaration.Name

        local v = if expr.Declaration.Value then evaluate(expr.Declaration.Value) else nilValue()
        scopes[#scopes][name] = v

        return v

    elseif expr.Type == "Call" then
        local fn = evaluate(expr.Call.Subject)

        if fn.Type ~= "function" then
            fail(`Cannot call a value of type '{ fn.Type }'.`)
            error(`Unreachable.`)
        end

        if not fn.Value.IsLuau and #expr.Call.Arguments < #fn.Value.Parameters then
            fail(`Function expects at least { #fn.Value.Parameters } argument(s) but only got { #expr.Call.Arguments }.`)
            error(`Unreachable.`)
        end

        local arguments = table.create<<Value>>(#expr.Call.Arguments)

        for i, a in expr.Call.Arguments do
            if a.Type == "Tuple" then
                local varargs = callFrames[#callFrames].VariadicArguments

                for vi, va in varargs do
                    arguments[i + vi - 1] = va
                end
            else
                arguments[i] = evaluate(a)
            end
        end

        if fn.Value.IsLuau then
            table.insert(callFrames, { VariadicArguments = {} })

            local returned = fn.Value.Function(arguments)

            table.remove(callFrames)
            return returned
        else
            local scope: Scope = {}

            for i, p in fn.Value.Parameters do
                scope[p] = arguments[i]
            end

            local variadicArgs = {}

            if #fn.Value.Parameters < #expr.Call.Arguments and fn.Value.Variadic then
                for i = #fn.Value.Parameters + 1, #expr.Call.Arguments do
                    table.insert(variadicArgs, evaluate(expr.Call.Arguments[i]))
                end
            end

            table.insert(scopes, scope)
            table.insert(callFrames, { VariadicArguments = variadicArgs })

            local success, data = pcall(runUnprotected, fn.Value.Body)

            table.remove(callFrames)
            table.remove(scopes)

            local returned: Value?

            if success then
                returned = data
            elseif typeof(data) == "table" and (data :: any).NormalReturn == true then
                returned = (data :: any).NormalReturnValue
            else
                error(data)
            end

            return returned
        end
    elseif expr.Type == "Constant" then
        return expr.Constant

    elseif expr.Type == "Reference" then
        for i = #scopes, 1, -1 do
            local v = scopes[i][expr.Reference]
            if v then
                return v
            end
        end

        fail(`Unknown reference '{ expr.Reference }'.`)
        error(`Unreachable.`)

    elseif expr.Type == "BinaryOperation" then
        local leftEval = evaluate(expr.Left)
        local rightEval = evaluate(expr.Right)

        if expr.Operator == "==" or expr.Operator == "~=" or expr.Operator == ">" or expr.Operator == ">="
            or expr.Operator == "<" or expr.Operator == "<="
        then
            if expr.Operator ~= "==" and expr.Operator ~= "~=" then
                if leftEval.Type ~= "number" then
                    fail(`Expected LHS of '{ expr.Operator }' expression to be a number, got a { leftEval.Type } instead.`)
                    error(`Unreachable.`)
                end

                if rightEval.Type ~= "number" then
                    fail(`Expected RHS of '{ expr.Operator }' expression to be a number, got a { rightEval.Type } instead.`)
                    error(`Unreachable.`)
                end
            end

            local left = leftEval.Value
            local right = rightEval.Value

            if expr.Operator == "==" then
                return booleanValue(left == right)
            elseif expr.Operator == "~=" then
                return booleanValue(left ~= right)
            elseif expr.Operator == ">" then
                assert(typeof(left) == "number" and typeof(right) == "number")
                return booleanValue(left > right)
            elseif expr.Operator == ">=" then
                assert(typeof(left) == "number" and typeof(right) == "number")
                return booleanValue(left >= right)
            elseif expr.Operator == "<" then
                assert(typeof(left) == "number" and typeof(right) == "number")
                return booleanValue(left < right)
            elseif expr.Operator == "<=" then
                assert(typeof(left) == "number" and typeof(right) == "number")
                return booleanValue(left <= right)
            else
                unreachable(expr.Operator)
                error(`Unreachable.`)
            end
        elseif expr.Operator == ".." then
            if leftEval.Type ~= "string" then
                fail(`Expected LHS of '{ expr.Operator }' operation to be a string, got a { leftEval.Type } instead.`)
                error(`Unreachable.`)
            end

            if rightEval.Type ~= "string" then
                fail(`Expected RHS of '{ expr.Operator }' operation to be a string, got a { rightEval.Type } instead.`)
                error(`Unreachable.`)
            end

            return stringValue(leftEval.Value .. rightEval.Value)

        elseif expr.Operator == "=" then
            assert(expr.Left.Type == "Reference", "This should've been caught by the parser.")

            for i = #scopes, 1, -1 do
                local v = scopes[i][expr.Left.Reference]
                if v then
                    if i > 1 then
                        scopes[i][expr.Left.Reference] = rightEval
                    else
                        fail(`Cannot re-assign builtins.`)
                    end
                end
            end

            fail(`Cannot assign to undefined variable '{ expr.Left.Reference }'.`)
            error(`Unreachable.`)
        else
            if leftEval.Type ~= "number" then
                fail(`Expected LHS of '{ expr.Operator }' operation to be a number, got a { leftEval.Type } instead.`)
                error(`Unreachable.`)
            end

            if rightEval.Type ~= "number" then
                fail(`Expected RHS of '{ expr.Operator }' operation to be a number, got a { rightEval.Type } instead.`)
                error(`Unreachable.`)
            end

            local left = leftEval.Value
            local right = rightEval.Value

            if expr.Operator == "+" then
                return numberValue(left + right)
            elseif expr.Operator == "-" then
                return numberValue(left - right)
            elseif expr.Operator == "*" then
                return numberValue(left * right)
            elseif expr.Operator == "/" then
                return numberValue(left / right)
            elseif expr.Operator == "//" then
                return numberValue(left // right)
            elseif expr.Operator == "#" then
                fail(`'#' is not a valid binary operator.`)
                error(`Unreachable.`)
            else
                unreachable(expr.Operator)
                error(`Unreachable.`)
            end
        end
    elseif expr.Type == "UnaryOperation" then
        local operandEval = evaluate(expr.Operand)

        if expr.Operator == "-" then
            if operandEval.Type ~= "number" then
                fail(`Cannot negate a { operandEval.Type }.`)
                error(`Unreachable.`)
            end

            return numberValue(-operandEval.Value)

        elseif expr.Operator == "#" then
            if operandEval.Type == "string" or operandEval.Type == "list" then
                return numberValue(#operandEval.Value)
            else
                fail(`Cannot get the length of a { operandEval.Type }.`)
                error(`Unreachable.`)
            end
        else
            unreachable(expr.Operator)
            error(`Unreachable.`)
        end
    elseif expr.Type == "Function" then
        local params = table.create<<string?>>(#expr.Function.Parameters)

        for i, p in expr.Function.Parameters do
            params[i] = p.Name
        end

        -- TODO luau extraneous annotation
        local f: Value = {
            Type = "function",
            Value = {
                IsLuau = false,
                Parameters = params,
                Variadic = expr.Function.Variadic.Present,
                Body = expr.Function.Body,
            },
        }

        if expr.Function.Name then
            scopes[#scopes][expr.Function.Name] = f
        end

        return f
    elseif expr.Type == "Return" then
        assert(#callFrames > 1, "'return' expression appeared outside of a function call frame, this should've failed to parse.")

        error({
            NormalReturn = true,
            NormalReturnValue = if expr.Return then evaluate(expr.Return) else unitValue(),
        })
    elseif expr.Type == "List" then
        local values = table.create<<Value?>>(#expr.List)

        for i, v in expr.List do
            values[i] = evaluate(v)
        end

        return {
            Type = "list",
            Value = values,
        }
    elseif expr.Type == "VariadicArguments" then
        return callFrames[#callFrames].VariadicArguments[1] or nilValue()

    elseif expr.Type == "VariadicSelection" then
        local varargs = callFrames[#callFrames].VariadicArguments
        local index = evaluate(expr.Selection)
        assert(index.Type == "number", `Variadic selection was expected to be a number, got { index.Type }.`)

        return varargs[index.Value] or nilValue()

    elseif expr.Type == "VariadicLength" then
        local varargs = callFrames[#callFrames].VariadicArguments
        return numberValue(#varargs)

    elseif expr.Type == "IfCondition" then
        table.insert(scopes, {})
        local conditionResult = evaluate(expr.Condition)
        local evalResult = unitValue()

        if conditionResult.Value then
            evalResult = runUnprotected(expr.IfBody)

        elseif expr.ElseBody then
            evalResult = runUnprotected(expr.ElseBody)
        end

        table.remove(scopes)
        return evalResult

    elseif expr.Type == "ReadIndex" then
        local list = evaluate(expr.List)
        assert(list.Type == "list", `Expected a list as the indexed value, got { list.Type }.`)

        local index = evaluate(expr.Index)
        assert(index.Type == "number", `Expected a number as the index value, got { index.Type }.`)

        return list.Value[index.Value] or nilValue()

    elseif expr.Type == "WriteIndex" then
        local list = evaluate(expr.List)
        assert(list.Type == "list", `Expected a list as the indexed value, got { list.Type }.`)

        local index = evaluate(expr.Index)
        assert(index.Type == "number", `Expected a number as the index value, got { index.Type }.`)

        local value = evaluate(expr.Value)

        if value.Type == "nil" then
            list.Value[index.Value] = nil
        else
            list.Value[index.Value] = value
        end

        return value

    elseif expr.Type == "TypeAliasDeclaration" then
        return unitValue()
    else
        unreachable(expr.Type)
        error(`Unreachable.`)
    end
end

function runUnprotected(block: Block): Value
    local last = unitValue()

    for _, expr in block do
        local result = evaluate(expr)

        if expr.Type == "Return" then
            return result
        end

        last = result
    end

    return last
end

function caw.run(block: Block): Value
    callFrames = { { VariadicArguments = {} } }
    scopes = { env }

    local success, data = pcall(runUnprotected, block)
    table.remove(callFrames)

    if success then
        return data
    else
        local msg = tostring(data)
        local _, p = string.find(msg, ".luau:%d+:")

        while p do
            msg = string.sub(msg, p + 2, #msg)
            _, p = string.find(msg, ".luau:%d+:")
        end

        print(msg)
        return unitValue()
    end
end

function caw.renderCodeSnippet(program: string, err: Diagnostic, write: (string) -> ()?)
    write = write or print

    local sourceLines = string.split(program, "\n")

    if err.span.start.line - 1 > 0 then
        write(sourceLines[err.span.start.line - 1])
    end

    local startColumn = caw.columnOf(err.span.start)
    local stopColumn = caw.columnOf(err.span.stop)
    local lines = table.create<<string?>>(err.span.stop.line - err.span.start.line)

    for i = err.span.start.line, err.span.stop.line do
        table.insert(lines, sourceLines[i])
    end

    for i, line in lines do
        write(line)

        local length
        local push

        if i == 1 then
            length = if #lines == 1 then stopColumn - startColumn - 1 else #line - startColumn + 2
            push = startColumn - 1
        elseif i == #lines then
            length = stopColumn
            push = 0
        else
            local empty = string.find(line, "%S") or 1
            length = #line - empty + 1
            push = empty - 1
        end

        if length > 0 then
            write(`{ string.rep(" ", push) }{ string.rep("-", length) }`)
        end
    end

    if err.span.stop.line + 1 <= #sourceLines then
        write(sourceLines[err.span.stop.line + 1])
    end

    write("")
end

function caw.logErrors(program: string, errors: { read Diagnostic? }, write: (string) -> ()?)
    write = write or print

    for _, err in errors do
        write(`{ caw.positionToString(err.span.start) }: { err.message }`)

        if err.span.start.offset ~= 1 or err.span.stop.offset ~= 1 then
            print("")
            caw.renderCodeSnippet(program, err, write)
        end
    end
end

function caw.columnOf(position: Position)
    return position.offset - position.lineBeginning + 1
end

function caw.positionToString(position: Position)
    return `{ position.line }:{ caw.columnOf(position) }`
end

return table.freeze(caw)
