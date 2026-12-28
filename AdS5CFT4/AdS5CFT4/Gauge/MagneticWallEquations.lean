import AdS5CFT4.Gauge.MagneticWallGeometry

/-! # Magnetic zero-temperature radial Einstein–Maxwell equations
Five cover coordinates (ρ,t,z,x,y), with independent positive warps
along parallel and transverse directions. Magnetic F=B dx∧dy is the
field strength of a Landau-gauge connection. We contract the original
Maxwell stress tensor in the complete varying metric, not only at its
magnetic product endpoint. Lengths are in AdS units; B is the bulk field. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall
open Matrix Real
open scoped BigOperators Matrix
abbrev Ax:=Fin 4
abbrev Dir:=Option Ax
def Z (P W:ℝ):Ax→ℝ:= ![-P,P,W,W]
def slope (u v:ℝ):Ax→ℝ:= ![u,u,v,v]
def xy (B:ℝ) (a b:Dir):ℝ:=
  if a=some 2 ∧ b=some 3 then B else if a=some 3 ∧ b=some 2 then -B else 0
def normF (P W B:ℝ):=∑a:Dir,∑b:Dir,(xy B a b)^2/(diag (Z P W) a*diag (Z P W) b)
def matter (P W B:ℝ) (a b:Dir):=
  ((∑k:Dir,xy B a k*xy B b k/diag (Z P W) k)-grid (Z P W) a b*normF P W B/6)/2
theorem field_magnitude (P W B:ℝ):normF P W B=2*(B/W)^2:=by
  norm_num [normF,xy,diag,Z,Fintype.sum_option,Fin.sum_univ_four,div_pow,pow_two] <;>ring
def isPlane (d:Dir):Prop:=d=some 2 ∨ d=some 3
instance (d:Dir):Decidable (isPlane d):=inferInstanceAs (Decidable (_ ∨ _))
theorem source (P W B:ℝ) (p:0<W) (a b:Dir):matter P W B a b=
    (if isPlane a then (B/W)^2/3 else -(B/W)^2/6)*grid (Z P W) a b:=by
  unfold matter;rw [field_magnitude]
  rcases a with _|i <;>rcases b with _|j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [Fintype.sum_option,Fin.sum_univ_four,grid,diag,xy,isPlane,Z] <;>field_simp [p.ne'] <;>ring
def einstein (P W B u v du dv:ℝ):Prop:=∀a b:Dir,
  ric (Z P W) (slope u v) (slope du dv) a b=
    (-4)*grid (Z P W) a b+matter P W B a b
def rr (u v m:ℝ):=u^2+4*u*v+v^2 - (6-m/4)
def aEq (u v m:ℝ):=4+m/6-2*(u+v)*u
def vEq (u v m:ℝ):=4-m/3-2*(u+v)*v
theorem reduced (P W B u v du dv:ℝ) (p:0<P) (w:0<W):
    einstein P W B u v du dv ↔
      rr u v ((B/W)^2)=0 ∧ du=aEq u v ((B/W)^2) ∧ dv=vEq u v ((B/W)^2):=by
  have s (u v:ℝ):(∑i:Ax,slope u v i)=2*(u+v):=by simp [slope,Fin.sum_univ_four];ring
  have s2:(∑i:Ax,(slope u v i)^2)=2*u^2+2*v^2:=by simp [slope,Fin.sum_univ_four];ring
  constructor
  · intro e;have R:=e none none;have A:=e (some 1) (some 1);have V:=e (some 2) (some 2)
    rw [ricci_rr,s,s2,source P W B w] at R
    rw [ricci_ff,s,source P W B w] at A V
    simp [slope,Z,grid,diag,isPlane] at R A V
    have a:du=aEq u v ((B/W)^2):=by unfold aEq;apply mul_left_cancel₀ p.ne';linear_combination (norm:=ring_nf) -A
    have b:dv=vEq u v ((B/W)^2):=by unfold vEq;apply mul_left_cancel₀ w.ne';linear_combination (norm:=ring_nf) -V
    exact ⟨by unfold rr;rw [a,b] at R;unfold aEq vEq at R;linear_combination R/2,a,b⟩
  · rintro ⟨h,rfl,rfl⟩ a b;rw [source P W B w];unfold rr at h
    cases a with
    | none=>cases b with
      | none=>rw [ricci_rr,s,s2];simp [aEq,vEq,grid,diag,isPlane];linear_combination 2*h
      | some j=>rw [(ricci_rf _ _ _ _).1];simp [grid]
    | some i=>cases b with
      | none=>rw [(ricci_rf _ _ _ _).2];simp [grid]
      | some j=>rw [ricci_ff,s];by_cases e:i=j
                · subst j;fin_cases i <;>simp [slope,grid,diag,isPlane,Z,aEq,vEq] <;>ring
                · simp [e,grid]
theorem magnetic_jet {W:ℝ→ℝ} {r B v:ℝ} (w:0<W r) (V:HasDerivAt W (2*W r*v) r):
    HasDerivAt (fun t=>(B/W t)^2) (-4*(B/W r)^2*v) r:=by
  apply (((hasDerivAt_const r B).div V w.ne').pow 2).congr_deriv
  change _*((B/W r)^(_ : ℕ))*_ = _
  simp only [Pi.div_apply,Pi.pow_apply,Nat.reduceSub,pow_one]
  ring_nf;linear_combination (norm:=ring_nf) (-(B^2)*v*4*(W r)⁻¹^2) * (mul_inv_cancel₀ w.ne')
#print axioms source
#print axioms reduced
#print axioms magnetic_jet
end AdS5CFT4.Gauge.MagneticWall
