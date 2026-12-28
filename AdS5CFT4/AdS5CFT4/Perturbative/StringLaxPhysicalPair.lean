import AdS5CFT4.Perturbative.StringLaxConnection
import AdS5CFT4.Perturbative.StringMonodromy
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Restored abstract on-shell closed-string matrix transport on either
of the actual signed D3 quadrics. Periodic embedding implies periodic
currents through genuine derivatives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax
open AdS5CFT4.Moduli.IIB Matrix Complex
open scoped BigOperators Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
variable {n:ℕ}
structure Smooth (Y:Sheet n):Prop where
  x:Continuous Y.x.uncurry
  u:Continuous Y.u.uncurry
  v:Continuous Y.v.uncurry
  tT:Continuous Y.tt.uncurry
  ts:Continuous Y.mix.uncurry
theorem cont_current {P:Type*} [TopologicalSpace P] (S:V n) (k:ℝ) {f g:P→V n} (F:Continuous f) (G:Continuous g):
    Continuous (fun u=>cx (current S k (f u) (g u))):=by
  apply continuous_matrix;intro i j
  change Continuous (fun p=>((2/k*(f p i*S j*g p j-g p i*S j*f p j):ℝ):ℂ))
  fun_prop
theorem cont_mix {P:Type*} [TopologicalSpace P] (z:ℂ) {a b:P→CM n} (A:Continuous a) (B:Continuous b):
    Continuous (fun t=>mixL z (a t) (b t)):=by
  have H:(fun t=>mixL z (a t) (b t))=((1-z^2)⁻¹ • (a+z • b):P→CM n):=by funext t;rfl
  rw [H];exact (A.add (B.const_smul z)).const_smul ((1-z^2)⁻¹)
theorem cont_diff {P:Type*} [TopologicalSpace P] (S:V n) (k:ℝ) {x u y v:P→V n}
    (X:Continuous x) (U:Continuous u) (Y:Continuous y) (V:Continuous v):
    Continuous (fun t=>cx (differential S k (x t) (u t) (y t) (v t))):=by
  simp only [differential,cx_add];exact (cont_current S k Y U).add (cont_current S k X V)
def physicalPair (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (O:onQuadric S k X)
    (NH:∀i,S i≠0) (E:EL S X) (Sm:Smooth X) {z:ℂ} (Z:1-z^2≠0):Closed.Pair (CM n) where
  a:=Ltime S k X z
  b:=Lspace S k X z
  bt:=dSt S k X z
  as':=dTs S k X z
  cb:=cont_mix z (cont_current S k Sm.x Sm.v) (cont_current S k Sm.x Sm.u)
  cbt:=cont_mix z (cont_diff S k Sm.x Sm.v Sm.u Sm.ts) (cont_diff S k Sm.x Sm.u Sm.u Sm.tT)
  dt:=fun t s=>(partials S k X z t s).1
  ds:=fun t s=>(partials S k X z t s).2
  flat:=actual_flat S K X O NH E Z
theorem periodic_vel (X:Sheet n) (L:ℝ) (P:∀t s,X.x t (s+L)=X.x t s) (t s:ℝ):
    X.u t (s+L)=X.u t s ∧ X.v t (s+L)=X.v t s:=by
  constructor
  · have F:(fun t=>X.x t (s+L))=(fun t=>X.x t s):=funext fun t=>P t s
    rw [←(X.dt t (s+L)).deriv,F,(X.dt t s).deriv]
  · have D:HasDerivAt (fun q=>X.x t (q+L)) (X.v t (s+L)) s:=by
      simpa [Function.comp_def] using (X.ds t (s+L)).scomp s ((hasDerivAt_id' s).add_const L)
    rw [←D.deriv,show (fun q=>X.x t (q+L))=X.x t from funext (P t),(X.ds t s).deriv]
theorem time_current_periodic (S:V n) (k:ℝ) (X:Sheet n) (z L:ℝ)
    (P:∀t s,X.x t (s+L)=X.x t s) (t:ℝ):
    Ltime S k X z t L=Ltime S k X z t 0:=by
  have C:=P t 0;have V:=periodic_vel X L P t 0
  simp only [zero_add] at C V
  simp only [Ltime,Jt,Js,C,V.1,V.2]
def traceR:CM n→L[ℝ]ℂ:=(Matrix.traceLinearMap (α:=ℝ) (R:=ℂ) (n:=Fin n)).toContinuousLinearMap
theorem closed_string_traces (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (O:onQuadric S k X)
    (NH:∀i,S i≠0) (E:EL S X) (Sm:Smooth X) {z:ℂ} (Z:1-z^2≠0) {L:ℝ} (L0:0≤L)
    (P:∀t s,X.x t (s+L)=X.x t s) (m:ℕ) (t u:ℝ):
    (Closed.travel (physicalPair S K X O NH E Sm Z) t L^m).trace=
    (Closed.travel (physicalPair S K X O NH E Sm Z) u L^m).trace:=by
  let Q:=physicalPair S K X O NH E Sm Z
  have V (t:ℝ):Q.a t L=Q.a t 0:=by
    have C:=P t 0;have V:=periodic_vel X L P t 0
    simp only [zero_add] at C V
    change Ltime S k X z t L=Ltime S k X z t 0
    simp only [Ltime,Jt,Js,C,V.1,V.2]
  exact Closed.traces Q L0 V traceR (fun A B=>Matrix.trace_mul_comm A B) m t u
end AdS5CFT4.Perturbative.StringLax
#print axioms AdS5CFT4.Perturbative.StringLax.closed_string_traces
