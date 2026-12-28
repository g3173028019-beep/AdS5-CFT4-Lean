import AdS5CFT4.Perturbative.GiantBoundaryReflection
import Mathlib.Data.Matrix.Block

/-! Genuine rational auxiliary binary reflection equation.
The actual O(4) four scalar impurity matrix will be factored into
two copies of these matrices with opposite diagonal boundary
parameters and a fixed flavor phase; this is not a scalar
reflection ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex Matrix Finset

abbrev BSite:=Fin 2×Fin 2

def checkR(h u:ℂ):Matrix BSite BSite ℂ:=fun i j=>
  (if i=j then h else 0)+(if i=(j.2,j.1) then u else 0)

def dK(c u:ℂ)(a:Fin 2):ℂ:=if a=0 then c+u else c-u

def firstK(c u:ℂ):Matrix BSite BSite ℂ:=diagonal (fun i=>dK c u i.1)

def checkAct(h u:ℂ)(f:BSite→ℂ):BSite→ℂ:=fun i=>h*f i+u*f (i.2,i.1)
def edgeAct(c u:ℂ)(f:BSite→ℂ):BSite→ℂ:=fun i=>dK c u i.1*f i

theorem binary_reflection(h c u v:ℂ)(f:BSite→ℂ):
    checkAct h (u-v) (edgeAct c u (checkAct h (u+v) (edgeAct c v f)))=
      edgeAct c v (checkAct h (u+v) (edgeAct c u (checkAct h (u-v) f))):=by
  funext i
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> simp [checkAct,edgeAct,dK] <;> ring

#print axioms binary_reflection
end AdS5CFT4.Perturbative.GiantBoundary
