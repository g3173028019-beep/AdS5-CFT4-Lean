import AdS5CFT4.Perturbative.StringLaxCurrent
/-! # String Euler--Lagrange conservation and true Maurer--Cartan identity -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax
open AdS5CFT4.Moduli.IIB Matrix
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {n:ℕ}
abbrev Fld (A:Type*):=ℝ→ℝ→A
structure Sheet (n:ℕ) where
  x : Fld (V n)
  u : Fld (V n)
  v : Fld (V n)
  tt : Fld (V n)
  mix : Fld (V n)
  ss : Fld (V n)
  dt:∀t s,HasDerivAt (fun q=>x q s) (u t s) t
  ds:∀t s,HasDerivAt (x t) (v t s) s
  dtt:∀t s,HasDerivAt (fun q=>u q s) (tt t s) t
  dsv:∀t s,HasDerivAt (fun q=>v q s) (mix t s) t
  dtu:∀t s,HasDerivAt (u t) (mix t s) s
  dss:∀t s,HasDerivAt (v t) (ss t s) s
def onQuadric (S:V n) (k:ℝ) (X:Sheet n):Prop:=∀t s,g S (X.x t s) (X.x t s)=k
theorem tangent (S:V n) {k:ℝ} (X:Sheet n) (H:onQuadric S k X) (t s:ℝ):
    g S (X.x t s) (X.u t s)=0 ∧ g S (X.x t s) (X.v t s)=0:=by
  have A:=(g_deriv S (X.dt t s) (X.dt t s)).deriv
  have B:=(g_deriv S (X.ds t s) (X.ds t s)).deriv
  rw [show (fun z=>g S (X.x z s) (X.x z s))=fun _=>k from funext (fun z=>H z s)] at A
  rw [show (fun z=>g S (X.x t z) (X.x t z))=fun _=>k from funext (fun z=>H t z)] at B
  simp only [deriv_const,g_symm S (X.u t s),g_symm S (X.v t s)] at A B
  exact ⟨by linarith,by linarith⟩
def EL (S:V n) (X:Sheet n):Prop:=∀t s w,g S (X.x t s) w=0→g S (X.tt t s-X.ss t s) w=0
theorem normal_force (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (H:onQuadric S k X)
    (NH:∀i,S i≠0) (E:EL S X) (t s:ℝ):
    X.tt t s-X.ss t s=(-(g S (X.u t s) (X.u t s)-g S (X.v t s) (X.v t s))/k) • X.x t s:=by
  let p:=X.x t s;let A:=X.tt t s-X.ss t s
  have H0:g S p p=k:=H t s
  have U:=tangent_normal S (X.dt t s) (X.dtt t s) (fun q=>(tangent S X H q s).1)
  have VV:=tangent_normal S (X.ds t s) (X.dss t s) (fun q=>(tangent S X H t q).2)
  have c:g S p A= -(g S (X.u t s) (X.u t s)-g S (X.v t s) (X.v t s)):=by simp [p,A,U,VV];ring
  funext i
  let w:V n:=fun j=>if j=i then 1 else 0
  let pW:=w-(g S p w/k) • p
  have W:g S p pW=0:=by rw [g_sub,g_smul,H0,div_mul_cancel₀ _ K,sub_self]
  have J:=E t s pW W
  have L (u:V n):g S u w=S i*u i:=by simp [g,w,mul_ite]
  change g S A pW=0 at J
  simp only [pW,g_sub,g_smul,L,g_symm S A p,c] at J
  change A i=(-(g S (X.u t s) (X.u t s)-g S (X.v t s) (X.v t s))/k)*p i
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show S i*(A i-(-(g S (X.u t s) (X.u t s)-g S (X.v t s) (X.v t s))/k)*p i)=0 by linear_combination J)).resolve_left (NH i)
def Jt (S:V n) (k:ℝ) (X:Sheet n):Fld (RM n):=fun t s=>current S k (X.x t s) (X.u t s)
def Js (S:V n) (k:ℝ) (X:Sheet n):Fld (RM n):=fun t s=>current S k (X.x t s) (X.v t s)
theorem maurer_identity (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (H:onQuadric S k X) (t s:ℝ):
    differential S k (X.x t s) (X.v t s) (X.u t s) (X.mix t s)-
      differential S k (X.x t s) (X.u t s) (X.v t s) (X.mix t s)+
      br (Jt S k X t s) (Js S k X t s)=0:=by
  have h:=tangent S X H t s
  unfold Jt Js differential
  rw [current_bracket S K _ _ _ (H t s) h.1 h.2,anti S k (X.v t s) (X.u t s)]
  module
theorem conservation (S:V n) {k:ℝ} (K:k≠0) (X:Sheet n) (H:onQuadric S k X)
    (NH:∀i,S i≠0) (E:EL S X) (t s:ℝ):
    differential S k (X.x t s) (X.u t s) (X.u t s) (X.tt t s)-
      differential S k (X.x t s) (X.v t s) (X.v t s) (X.ss t s)=0:=by
  unfold differential;rw [show current S k (X.u t s) (X.u t s)=0 by unfold current;simp,
    show current S k (X.v t s) (X.v t s)=0 by unfold current;simp,zero_add,zero_add,←curSub,
    normal_force S K X H NH E t s,radial]
end AdS5CFT4.Perturbative.StringLax
#print axioms AdS5CFT4.Perturbative.StringLax.conservation
