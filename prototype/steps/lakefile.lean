import Lake

open Lake DSL

package steps

require fvdep from "../.."

lean_lib Steps

lean_exe bench where
  root := `Bench
