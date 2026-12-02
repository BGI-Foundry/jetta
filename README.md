# JeTTa

**A compiler from [MeTTa](https://metta-lang.dev) to JVM bytecode.**

MeTTa is a non-deterministic, multi-valued, term-rewriting language used for
probabilistic programming and logical inference. JeTTa compiles it — ahead of
time — to ordinary `.class` files that run on any JVM, so MeTTa programs get
HotSpot's JIT, the JVM's GC, and (soon) first-class Java interop for free.

The architectural bet is **partial evaluation with a runtime fallback**:
pre-compute everything that is static, defer what isn't, and share one code path
between compile time and call time. The behavioural reference is the Rust
interpreter [`trueagi-io/hyperon-experimental`](https://github.com/trueagi-io/hyperon-experimental);
JeTTa aims to produce byte-for-byte identical answers on its test suite.

- **Version:** `0.11.0` · **License:** MIT · **Runtime:** Java 17+

> **Status.** JeTTa is under active development. The fundamentals — symbols,
> pattern match, equality, chaining, non-determinism, spaces, mutable state and
> module imports — work today, and so does the type system (GADTs, dependent
> types, propagation, inference). **The reference topic suite passes in full,
> 22 of 22, and so does every file of the MeTTa-TS parity corpus that hyperon
> itself passes, 44 of 44.** hyperon's own `stdlib.metta` is compiled once,
> shipped inside the compiler and **imported by every program by default**, as
> the reference does (`--no-stdlib` opts out), so stdlib entries written in
> MeTTa come from the reference file rather than being reimplemented. The
> remaining gap is minimal MeTTa's *stepwise* evaluation — `eval` as exactly
> one rewrite, `chain`/`function`/`return` as steps — which a compiler that
> evaluates everything in one go answers differently; see
> [known divergences](#known-divergences).

---

## Requirements

- A **Java 17** (or newer) JDK. That's it — the Gradle wrapper (`./gradlew`)
  fetches everything else, and the ANTLR parser is generated during the build.

If you have several JDKs installed, point Gradle at a 17 toolchain, e.g.:

```sh
export JAVA_HOME=/path/to/jdk-17
```

## Build

```sh
./gradlew build          # compile every module, run tests, refresh bin/jettac.jar
./gradlew test           # just the unit tests (all modules)
./gradlew :frontend:test # tests for a single module
```

A successful `build` copies a self-contained "shadow" jar to **`bin/jettac.jar`**.
The wrapper scripts `bin/jettac` (compile) and `bin/jetta` (run) simply call
`java` against that jar, so once it's built you don't need Gradle to use JeTTa.

## Quick start — "Hello, MeTTa"

Create a file `hello.metta`:

```metta
; A rule: greet(x) rewrites to (Hello x).
(= (greet $x) (Hello $x))

; Lines starting with `!` are *runs* — they execute.
!(println! (greet MeTTa))
```

Compile it to a directory, then run the generated program:

```sh
# 1. Compile  →  writes hello.class + space artifacts into out/
bin/jettac hello.metta -d out

# 2. Run  →  prints:  (Hello MeTTa)
java -Djetta.dataDir=out -cp out:bin/jettac.jar hello
```

That's the whole loop. A few things worth knowing:

- **`!expr` runs, a plain expression does not.** A top-level expression without
  `!` is added to the program's knowledge base (its *space*); only `!expr` forms
  execute. To *see* a result in a compiled program, print it (`!(println! …)`) or
  assert on it (`!(assertEqual …)`) — the generated `main` returns the last run's
  value but does not auto-print it. (The REPL, below, does print every result.)
- **`-Djetta.dataDir=out`** tells the running program where to find the space
  artifacts written at compile time. Omit it and the program runs against an
  empty space — fine for pure arithmetic, wrong as soon as you use `match &self`.

### The REPL

For quick experiments, start an interactive session:

```sh
bin/jettac -i
```

Type an expression, then press **ENTER on an empty line** to evaluate it;
type `:exit` to quit. Unlike a compiled program, the REPL prints every result:

```
> !(+ 1 2)

3
> :exit
```

## Command-line reference

### `jettac` — the compiler

```sh
bin/jettac [SOURCES...] [OPTIONS]
```

| Option | Meaning |
| --- | --- |
| `-d, --directory <dir>` | Output directory for `.class` files and space artifacts (default: `.`) |
| `-i, --interactive` | Start the REPL instead of compiling |
| `--ir` | Also dump the fully-typed intermediate representation to `<Name>.jir` |
| `-D, --debug` | Verbose (debug-level) compiler logging |
| `-n, --no-greetings` | Suppress the startup banner |
| `--version` | Print the version and exit |

### Running a compiled program

The generated class has a `main`, so any of these work:

```sh
java -Djetta.dataDir=out -cp out:bin/jettac.jar hello   # explicit, self-contained
```

`bin/jetta` is a shortcut that puts the current directory and `jettac.jar` on the
classpath — convenient when you run from inside the output directory:

```sh
cd out && ../bin/jetta -Djetta.dataDir=. hello
```

## What compilation produces

For a source `Foo.metta`, `jettac … -d out` writes into `out/`:

| Artifact | What it is |
| --- | --- |
| `Foo.class` | The compiled program (JVM bytecode) |
| `Foo.jtsf` | The program's *space* — its knowledge base of atoms — in a packed binary format |
| `Foo.indices/` | Pre-built match indices for patterns known at compile time (`.jtsi`, ~15–20× compressed) |
| `Foo.manifest.json` | Metadata tying the above together (module list, fingerprints) |
| `Foo.jir` | *(only with `--ir`)* the fully-typed IR, as readable text |

The `.jtsf` / `.indices` / `.manifest.json` files are why running a program
needs `-Djetta.dataDir`: they *are* the program's initial knowledge base.

## Project layout

Eight Gradle modules; the compilation pipeline flows one direction
(`.metta` → parse → rewrite → resolve/type → bytecode):

| Module | Responsibility |
| --- | --- |
| **frontend-api** | Shared IR types (`Atom`, `Expression`, `Symbol`, `Grounded`, arrow types) — no logic |
| **frontend** | ANTLR parser, the rewriter chain, resolver and type inference |
| **backend** | ASM bytecode emission (`Emitter`, `FunctionEmitter`, …) |
| **runtime** | Execution support: `JettaProgram`, `Matcher`, and the `space/` store + serialization |
| **compiler** | Orchestrator + CLI (`Main.kt`); produces the shadow jar |
| **server** | Ktor-based REPL/HTTP service |
| **logger** | Common logging |
| **test-runner** | Batch-compiles and runs a directory of `.metta` files, emitting a pass/fail report |

## Examples & tests

- **`examples/`** — checked-in `.metta` programs (`intro/`, `symbolic/`,
  `interp/`, `b2backchain/`) that double as ground-truth references.
- **`tests/metta/`** — programs mirroring the hyperon reference suite, named
  `<letter><digit>_<topic>.metta` (topic × complexity: `a` symbols/match,
  `b` equality/chaining/non-det, `c` grounded values/spaces/PLN, `d` types,
  `e` mutation/states, `f` modules/imports, `g` doc atoms).
- **`tests/hyperon/`** — reference-semantics probes, one behaviour per file, every
  expected answer measured on hyperon's `metta-repl`. Known divergences are listed
  in `tests/hyperon/.xfail` with their cause, so a fix shows up as one
  `UNEXPECTED_PASS`.
- **Unit tests** live per module under `src/test/kotlin` (JUnit 5).

## How it works (the short version)

- **Non-determinism is a `List<Atom>` return.** A function that can yield several
  results returns a list; composition takes the cartesian product.
- **Rules live in the space as ordinary atoms.** `(= lhs rhs)` is both a compiled
  function *and* a space fact, so `match &self (= …)` queries and compiled calls
  see the same rules — there is no separate rule database.
- **Match indices are partial-evaluated.** Patterns known at compile time get
  pre-built indices on disk; unknown patterns build the same structure lazily at
  runtime — one code path, two trigger points.
- **The non-determinism strategy is one swappable pair of functions**
  (`map` / `flatMap`), which is the seam for future parallel / sampling / beam
  execution without touching the compiler or user code.

For the design in depth, see [`CLAUDE.md`](CLAUDE.md) (and the design notes
kept under `docs/`).

## Compatibility & correctness

Every program is checked against `hyperon-experimental` for the same answer.
Group-by-group coverage of the reference topic suite (`a`–`g`) — **all 22 topic
tests pass** as of `0.11.0`:

| Group | Feature | Pass | Status |
| --- | --- | --- | --- |
| a | symbols / match | 3 / 3 | ✅ full |
| b | equality · chaining · non-det | 6 / 6 | ✅ full · incl. eval-time `BadArgType` on data |
| c | grounded values · spaces · PLN | 3 / 3 | ✅ full · grounded ops, spaces, PLN truth values |
| d | types (GADT · dependent · propagation · auto) | 5 / 5 | ✅ full · currying + higher-order `fmap` |
| e | mutation / states | 3 / 3 | ✅ full · KB writes + state cells |
| f | modules / imports | 1 / 1 | ✅ full · runtime-ordered `import!` |
| g | doc atoms (`get-doc` / `help!`) | 1 / 1 | ✅ full |

Run the suite yourself with `./gradlew :test-runner:run`; it writes a per-test
report to `tests/reports/`.

Beyond the topic suite, three more measurements:

| Measurement | Result | What it says |
| --- | --- | --- |
| MeTTa-TS corpus, files hyperon itself passes | **44 / 44** | real programs the reference runs correctly |
| MeTTa-TS corpus, all 124 files | 58 / 124 | most of the rest are MeTTa-TS extensions or fail on hyperon too |
| `tests/hyperon/` probes | 11 / 13 | selected from where divergences were found, so biased low |

A rough overall estimate: **about 90% of hyperon's behaviour on ordinary
programs**, 80–85% counting minimal MeTTa's stepwise semantics in full.

### Known divergences

- **`eval` is a full reduction, not one step.** hyperon's `(eval (ff))` over
  `(= (ff) (gg)) (= (gg) 42)` answers `(gg)`; JeTTa answers `42`. `chain`,
  `function` and `return` are likewise not stepwise (`tests/hyperon` h03).
- **A minimal-MeTTa body of an `Atom`-result function** is evaluated past its
  `return` (h13). An `Atom`-result function written any other way answers its
  body as a term, as the reference does.
- **A rule's result is not re-reduced**: `(unquote (quote (+ 1 2)))` answers
  `(+ 1 2)`, where hyperon goes on to `3`.
- A parameterised type is erased to `Atom` at the JVM level; the run-time `:`
  check still catches a mistyped application.

## License

[MIT](LICENSE) © trueagi-io.
