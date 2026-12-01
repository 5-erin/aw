-- aw.luau - @5-erin, 03/09/2026
local runTests = require("./staw")
local caw = require("./caw")

local hmProgram = [[

let a_toasting = function(toToast)
    let a_toaster = toToast + 1

    return tostring(toToast)
end

let a_toasted = a_toasting(42)

print(a_toasting, a_toasted) -- HMLIMIT: This is variadic, but there's no way to express that it takes any number of *unique* arguments.

let b_id = function(x)
    return x
end

let b_hello = b_id("hello")

print(b_hello)

let c_wrong = function(wrongAgain)
    let c_q = wrongAgain + 1
    let c_r = wrongAgain .. "World!"
end

function d_fac(n)
    if n > 1 then
        return n * d_fac(n - 1)
    else
        return n
    end
end

print(d_fac(5))

let e_swap = function(lis, in, jn)
    let e_vi = lis[in]
    let e_vj = lis[jn]

    lis[in] = e_vj
    lis[jn] = e_vi

    return e_vj
end

let e_cool_list_full_of_cool_things = { 1, 2, true }
let e_second = e_swap(e_cool_list_full_of_cool_things, 1, 3)
print(e_second)

function f_compose(f, g)
    return function(...)
        return g(f(...))
    end
end

let f_add = function(x)
    return x + 1
end

let f_mul = function(x)
    return x * 2
end

let f_addmul = f_compose(f_add, f_mul) -- HMLIMIT: `f_addmul` is inferred as `(...number) -> number` when it should actually be `(number) -> number`.
let f_result = f_addmul(2)
print(f_result)

]]

local snProgram = [[

let a_pushtype: (number) -> () = function(ax)
    let ay = ax .. ", world!" -- We report a type error here instead of `function(ax)` because `ax` was inferred as `number` by just the function assignment.
end

-- We can infer the return type as being `"One" | nil`.
let b_lowerbounds = function(bx)
    if bx == 1 then
        return "One"
    else
        return nil
    end
end

let b_bounds2 = function(by)
    by(-1)
    by(true)
    let bz: string = by(nil)
end

let b_genericlowerbounds = function(bh, bj)
    if true then
        return bh
    else
        return bj
    end
end

type c_semantic = (string | nil) & (number | nil)
let c_semA: c_semantic
let c_semB: nil

-- Both of these are allowed by semantic subtyping. `(string | nil) & (number | nil)` == `nil`.
c_semA = c_semB
c_semB = c_semA

-- We can do negation types.
let d_negation: string & ~"hello" & ~"goodbye" = "hi"
let d_negation2: ~~number = 5

function e_annotationConstrains(ex)
    let ey: number = ex
end

function f_id(fx)
    return fx
end

let f_hello = f_id("hello")

let f_idinstantiated: (number) -> number = f_id
let f_num = f_idinstantiated(5)

let g_sets: (string | number) & number = 5
let g_union: number | boolean = true

let h_hof = function(hx, hz, hw)
    let hn = hz(hx(hw))
    return hn
end

let h_compose = function(hx, hy)
    return function(hz)
        return hy(hx(hz))
    end
end

let h_add1 = function(hax)
    return hax + 1
end

let h_mul2 = function(hay)
    return hay * 2
end

let h_hofresult = h_hof(h_add1, h_mul2, 3)

let h_add1mul2 = h_compose(h_add1, h_mul2)
let h_result = h_add1mul2(4)

print(h_hofresult)
print(h_result)

let h_genericreturn = function(hg)
    let hgx = hg()
    return hgx
end

let i_list = function(l, i, t)
    return l[i] = t
end

let i_listbidi = function(l, i)
    let li: string = l[i]
end

function j_fac(jn)
    if jn == 1 then
        return jn
    else
        return jn * j_fac(jn - 1)
    end
end

print(j_fac(5))

]]

local npProgram = [[
type Red = "red"
type Blue = "blue"
type Color = Red | Blue
type Coloring = (Color) -> (Color) -> (Color) -> boolean
type Uncolorable = (Color) -> (Color) -> (Color) -> false

type Line = Coloring
  & ((Red) -> (Red) -> (Color) -> false)
  & ((Blue) -> (Blue) -> (Color) -> false)
  & ((Color) -> (Red) -> (Red) -> false)
  & ((Color) -> (Blue) -> (Blue) -> false)

type Triangle = Line
  & ((Red) -> (Color) -> (Red) -> false)
  & ((Blue) -> (Color) -> (Blue) -> false)

let lineIsUncolorable: issubtypeof<Line, Uncolorable> = valuenever
let triangleIsUncolorable: issubtypeof<Triangle, Uncolorable> = valuenever
]]

local programs = {
    hm = hmProgram,
    sn = snProgram,
    np = npProgram,
}

local program = hmProgram

local function unreachable(x: never): never
    error(`Unexpected branch with value '{ x }' ({ typeof(x) }), this is an internal error.`)
end

-- TODO luau any
local function prettyPrint(t: any, indent: string?)
    local initdent = indent or ""
    local s = `\{\n`
    indent = initdent .. "  "

    for k, v in t do
        if typeof(v) == "table" then
            s ..= `{ indent }{ k } = { prettyPrint(v, indent) },\n`
        else
            s ..= `{ indent }{ k } = { v },\n`
        end
    end

    s ..= `{ initdent }}`
    return s
end

local inferers = {
    hm = require("./awh"),
    sn = require("./awn"),
}

local logInference = false
local inferer: keyof<typeof(inferers)> = "hm"
local printAst = false

local helpText = [[

aw.luau - erin5/@PhoenixWhitefire.

Arguments:
    --program <A>    - Provide a string to parse, evaluate, and infer.
    --log-inference  - Enable logging for the inference algorithm.
    --inference <A>  - Select the inference algorithm: "hm".
    --ast            - Dump the generated AST of the program.
    --test           - Run tests.
    --help           - Show this help message and exit.
]]

if select("#", ...) > 0 then
    for i = 1, select("#", ...) do
        local arg = select(i, ...)

        if arg == "--program" then
            local programArg = select(i + 1, ...)

            if programArg then
                program = tostring(programArg)
            else
                print("Missing argument for '--program' command-line option.")

                return false
            end
        elseif arg == "--program-name" then
            local programNameArg = select(i + 1, ...)

            if programNameArg then
                program = programs[programNameArg]

                if not program then
                    print(`Invalid program '{ programNameArg }'.`)

                    return false
                end
            else
                print(`Missing argument for '--program-name' command-line option.`)

                return false
            end
        elseif arg == "--log-inference" then
            logInference = true

        elseif arg == "--inferer" then
            local algoArg = select(i + 1, ...)

            if algoArg then
                local algo = tostring(algoArg)

                if algo == "hm" or algo == "sn" then
                    --inferer = "hm" -- TODO luau cast
                    inferer = algo

                    if algo == "hm" then
                        program = hmProgram
                        print(`The default program will be 'hm'.\n`)
                    elseif algo == "sn" then
                        program = snProgram
                        print(`The default program will be 'sn'.\n`)
                    end
                else
                    print(`Invalid '--inferer' algorithm '{ algo }', please check '--help' for the supported algorithms.`)

                    return false
                end
            else
                print("Missing argument for '--inferer' command-line option.")

                return false
            end
        elseif arg == "--ast" then
            printAst = true
        elseif arg == "--test" then
            local prefix = select(i + 1, ...)
            runTests(prefix)

            return true
        elseif arg == "--help" then
            print(helpText)

            return true
        end
    end
end

local function renderCodeSnippet(err: caw.Diagnostic)
    -- abc
    -- cba

    local beforeNewline = #program - (string.find(string.reverse(program), "\n", #program - err.span.start.offset + 1) or #program)
    local afterNewline = string.find(program, "\n", err.span.stop.offset) or #program

    local prevLine = #program - (string.find(string.reverse(program), "\n", #program - beforeNewline + 1) or #program) + 1
    local nextLine = string.find(program, "\n", afterNewline + 1) or #program

    local firstLine = string.sub(program, prevLine, beforeNewline)
    print(firstLine)

    local spanning = string.sub(program, beforeNewline + 1, afterNewline)

    local lines = string.split(spanning, "\n")

    for i, line in lines do
        print(line)

        local length
        local push

        if i == 1 then
            length = if #lines == 1 then err.span.stop.column - err.span.start.column else #line - err.span.start.column + 2
            push = err.span.start.column - 1
        elseif i == #lines then
            length = #line - err.span.stop.column
            push = 0
        else
            local empty = string.find(line, "%S") or 1
            length = #line - empty + 1
            push = empty - 1
        end

        if length > 0 then
            print(`{ string.rep(" ", push) }{ string.rep("-", length) }`)
        end
    end

    local lastLine = string.sub(program, afterNewline + 1, nextLine)
    print(lastLine)

    print("")
end

local function logErrors(errors: { read caw.Diagnostic? })
    -- TODO annotation?
    for _, err in errors do
        print(`{ err.span.start.line }:{ err.span.start.column }: { err.message }`)

        if err.span.start.offset ~= 1 or err.span.stop.offset ~= 1 then
            renderCodeSnippet(err)
        end
    end
end

local result = caw.parse(program)

if printAst then
    print("AST:\n")
    print(prettyPrint(result.expressions))
    print("")
end

if #result.errors > 0 then
    print("Parsing incomplete:")

    logErrors(result.errors)

    print("")
else
    print("Output:")
    local returned = caw.run(result.expressions)

    if returned then
        print(`= { caw.valueToString(returned) }`)
    end
end

print("\n--")

if inferer == "hm" then
    inferers.hm(result.expressions, { LogInference = logInference })
elseif inferer == "sn" then
    local solveResult = inferers.sn.run(program, result.expressions, { LogInference = logInference, DumpResults = true })

    if #solveResult.typeErrors > 0 then
        logErrors(solveResult.typeErrors)
    end
else
    unreachable(inferer)
    error(`Unreachable.`)
end
