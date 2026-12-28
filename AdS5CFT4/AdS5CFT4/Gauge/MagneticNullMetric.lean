import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Null electric deformation of a static magnetic wall. Proper radial
ρ, oriented boundary coordinates (u,v,x,y), q_uv=P>0, q_uu=P h,
q_xx=q_yy=W>0. Keep arbitrary finite h; determinant and inverse are
exact, not linearized. This is the actual local EMCS geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Matrix Real
abbrev S:=Fin 2⊕Fin 2

def lorentz (P h:ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![P*h,P;P,0]
def lorentzInv (P h:ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,1/P;1/P,-h/P]
def q (P W h:ℝ) : Matrix S S ℝ :=
  Matrix.fromBlocks (lorentz P h) 0 0 (W • (1:Matrix (Fin 2) (Fin 2) ℝ))
def qi (P W h:ℝ) : Matrix S S ℝ :=
  Matrix.fromBlocks (lorentzInv P h) 0 0 ((1/W) • (1:Matrix (Fin 2) (Fin 2) ℝ))

theorem actual_inverse {P W:ℝ} (hp:0<P) (hw:0<W) (h:ℝ) :
    q P W h*qi P W h=1 ∧ qi P W h*q P W h=1 := by
  unfold q qi
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  have E:lorentz P h*lorentzInv P h=1 ∧ lorentzInv P h*lorentz P h=1:=by
    constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
      norm_num [lorentz,lorentzInv,Matrix.mul_apply,Fin.sum_univ_two] <;>field_simp <;>ring
  rw [E.1,E.2]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hw.ne']

theorem actual_density {P W:ℝ} (hp:0<P) (hw:0<W) (h:ℝ) :
    sqrt (-(q P W h).det)=P*W := by
  rw [q,Matrix.det_fromBlocks_zero₂₁,lorentz,Matrix.det_fin_two,
     Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]
  simp
  rw [show P*P*W^2=(P*W)^2 by ring,sqrt_sq (by positivity)]

/-- P'/P=2A, W'/W=2V, h'=d. All true radial extrinsic
components including the null term are retained. -/
def K (P W h A V d:ℝ):Matrix S S ℝ :=
  Matrix.fromBlocks (!![P*(A*h+d/2),P*A;P*A,0]:Matrix (Fin 2) (Fin 2) ℝ)
    0 0 ((W*V) • (1:Matrix (Fin 2) (Fin 2) ℝ))

def mix (A V d:ℝ):Matrix S S ℝ :=
  Matrix.fromBlocks (!![A,0;d/2,A]:Matrix (Fin 2) (Fin 2) ℝ) 0 0
    (V • (1:Matrix (Fin 2) (Fin 2) ℝ))

theorem actual_mixed {P W:ℝ} (hp:0<P) (hw:0<W) (h A V d:ℝ) :
    qi P W h*K P W h A V d=mix A V d := by
  rw [qi,K,mix,Matrix.fromBlocks_multiply]
  have e:lorentzInv P h*(!![P*(A*h+d/2),P*A;P*A,0]:Matrix (Fin 2) (Fin 2) ℝ)=
    !![A,0;d/2,A]:=by
    ext i j
    fin_cases i <;>fin_cases j <;> norm_num [lorentzInv,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp <;>ring
  rw [e]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hw.ne']
  field_simp

def Kjet (P W h A V d a b dd:ℝ):Matrix S S ℝ :=
  Matrix.fromBlocks (!![P*((2*A^2+a)*h+2*A*d+dd/2),P*(2*A^2+a);
    P*(2*A^2+a),0]:Matrix (Fin 2) (Fin 2) ℝ) 0 0
    ((W*(2*V^2+b)) • (1:Matrix (Fin 2) (Fin 2) ℝ))

theorem actual_metric_jet {r P W h A V d:ℝ}
    {p w H:ℝ→ℝ}
    (p0:p r=P) (w0:w r=W) (h0:H r=h)
    (dp:HasDerivAt p (2*A*P) r) (dw:HasDerivAt w (2*V*W) r) (dh:HasDerivAt H d r)
    (i j:S) :
    HasDerivAt (fun t=>q (p t) (w t) (H t) i j) (2*K P W h A V d i j) r := by
  have D:=dp.mul dh
  cases i with
  | inl i => cases j with
    | inl j =>
      fin_cases i <;>fin_cases j <;>simp [q,K,lorentz] <;>try exact hasDerivAt_const r (0:ℝ)
      · apply D.congr_deriv
        rw [p0,h0];ring
      · apply dp.congr_deriv;ring
      · apply dp.congr_deriv;ring
    | inr j => simp [q,K]; exact hasDerivAt_const r (0:ℝ)
  | inr i => cases j with
    | inl j => simp [q,K]; exact hasDerivAt_const r (0:ℝ)
    | inr j =>
      by_cases h':i=j
      · simp [q,K,h']; exact dw.congr_deriv (by ring)
      · simp [q,K,h']; exact hasDerivAt_const r (0:ℝ)

theorem actual_K_jet {r P W h A V d a b dd:ℝ}
    {p w H U V0 D:ℝ→ℝ}
    (p0:p r=P) (w0:w r=W) (h0:H r=h) (u0:U r=A) (v0:V0 r=V) (d0:D r=d)
    (dp:HasDerivAt p (2*A*P) r) (dw:HasDerivAt w (2*V*W) r) (dh:HasDerivAt H d r)
    (du:HasDerivAt U a r) (dv:HasDerivAt V0 b r) (ddd:HasDerivAt D dd r)
    (i j:S) :
    HasDerivAt (fun t=>K (p t) (w t) (H t) (U t) (V0 t) (D t) i j)
      (Kjet P W h A V d a b dd i j) r := by
  have T:=dp.mul ((du.mul dh).add (ddd.div_const 2))
  have R:=dp.mul du
  have G:=dw.mul dv
  cases i with
  | inl i => cases j with
    | inl j =>
      fin_cases i <;>fin_cases j <;>simp [K,Kjet] <;>try exact hasDerivAt_const r (0:ℝ)
      · apply T.congr_deriv
        simp only [Pi.add_apply,Pi.mul_apply]
        rw [p0,h0,u0,d0]; ring
      · apply R.congr_deriv;rw [p0,u0];ring
      · apply R.congr_deriv;rw [p0,u0];ring
    | inr j=>simp [K,Kjet]; exact hasDerivAt_const r (0:ℝ)
  | inr i=>cases j with
    | inl j=>simp [K,Kjet]; exact hasDerivAt_const r (0:ℝ)
    | inr j=>
      by_cases hj:i=j
      · simp [K,Kjet,hj]; apply G.congr_deriv;rw [w0,v0];ring
      · simp [K,Kjet,hj]; exact hasDerivAt_const r (0:ℝ)

#print axioms actual_inverse
#print axioms actual_density
#print axioms actual_mixed
#print axioms actual_metric_jet
#print axioms actual_K_jet
end AdS5CFT4.Gauge.MagneticNull
