import AdS5CFT4.Localization.WallClosed
import AdS5CFT4.Localization.WallRootLimit
/-! # A uniform integrable envelope through the FI collision
On a Weyl-vector ray eᵢ=b+t i, the numerator is an ordinary
Vandermonde in unit-circle eigenvalues. Comparing each chord with
its corresponding hyperbolic FI root removes all inverse powers of t.
This is essential: evaluating a singular alternant by a formal 0/0
limit alone would not evaluate the massless partition integral. -/
open Real MeasureTheory Matrix Finset Filter
noncomputable section
namespace AdS5CFT4.Localization.WallEnvelope
open WallHyper WallQuiver WallClosed
open AdS4CFT3.QuantumGas
def line (n:ℕ)(b t:ℝ):E n:=fun i ↦b+t*(i:ℝ)
theorem line_inj {n:ℕ}(b:ℝ){t:ℝ}(T:0< t):Function.Injective (line n b t):=by
  intro i j H;unfold line at H;have R:(i:ℝ)=(j:ℝ):=by nlinarith
  apply Fin.ext;exact_mod_cast R
theorem norm_phase (p x:ℝ):‖phase p x‖=1:=AdS4CFT3.Oscillatory.char_norm _ _
theorem pnat (p x:ℝ)(i:ℕ):phase (p*i) x=phase p x^i:=by
  unfold phase AdS4CFT3.Oscillatory.char;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
theorem linear_det {n:ℕ}(x:E n)(b t:ℝ):
    (A x (line n b t)).det=plane b x*(vandermonde (fun i ↦phase t (x i))).det:=by
  unfold plane;rw [←Matrix.det_mul_column (fun i ↦phase b (x i))]
  congr 1;ext i j;change phase (b+t*(j:ℝ)) (x i)=phase b (x i)*phase t (x i)^j.val
  rw [phase_add,pnat]
theorem chord (t u v:ℝ):‖phase t u-phase t v‖≤|q*t*(u-v)|:=by
  have H:phase t u-phase t v=phase t v*(Complex.exp (Complex.I*((q*t*(u-v):ℝ):ℂ))-1):=by
    unfold phase AdS4CFT3.Oscillatory.char;rw [mul_sub,mul_one,←Complex.exp_add]
    congr 2;push_cast;ring
  rw [H,norm_mul,norm_phase,one_mul];exact Real.norm_exp_I_mul_ofReal_sub_one_le
theorem root {n:ℕ}(b:ℝ){t:ℝ}(T:0< t){i j:Fin n}(J:i<j):
    q*t ≤ s (line n b t j-line n b t i):=by
  have D:1≤(j:ℝ)-(i:ℝ):=by
    have K:(i.val+1:ℝ)≤(j.val:ℝ):=by exact_mod_cast (show i.val+1≤ j.val from J)
    linarith
  have M:line n b t j-line n b t i=t*((j:ℝ)-(i:ℝ)):=by unfold line;ring
  rw [M];unfold q s
  have P:0≤ π*(t*((j:ℝ)-(i:ℝ))):=mul_nonneg pi_pos.le (mul_nonneg T.le (by linarith))
  have K:=self_le_sinh_iff.mpr P
  nlinarith only [K,mul_nonneg (mul_pos pi_pos T).le (sub_nonneg.mpr D)]
def vand {n:ℕ}(x:E n):=pairProd (fun i j ↦|x j-x i|)
theorem bound {n:ℕ}(x:E n)(b:ℝ){t:ℝ}(T:0< t):
    ‖(Δ x:ℂ)*Z n x (line n b t)‖≤ vand x:=by
  let e:=line n b t
  have I:=line_inj (n:=n) b T
  have D (i j:Fin n)(J:i<j):‖phase t (x j)-phase t (x i)‖≤|s (e j-e i)| * |x j-x i|:=by
    have L:=root b T J
    have U:=chord t (x j) (x i)
    rw [abs_mul,abs_of_pos (show 0< q*t by unfold q;positivity)] at U
    exact U.trans (mul_le_mul_of_nonneg_right (L.trans (le_abs_self _)) (abs_nonneg _))
  have M:‖(A x e).det‖≤|Δ e| * vand x:=by
    change ‖(A x (line n b t)).det‖≤ _
    rw [linear_det,Matrix.det_vandermonde,norm_mul,show ‖plane b x‖=1 by simp [plane,norm_prod,norm_phase],one_mul]
    simp only [norm_prod,Δ,vand,pairProd,abs_prod,←prod_mul_distrib,←Finset.filter_lt_eq_Ioi]
    refine prod_le_prod₀ (fun _ _ ↦by positivity) (fun i _ ↦?_);apply prod_le_prod₀ (fun _ _ ↦norm_nonneg _) (fun j hj ↦?_);exact D i j (by simpa using hj)
  have H:=cleared x e I
  have Y:0 < |Δ e|:=abs_pos.mpr (Δ_nonzero I)
  rw [←H,show B e*(Δ x:ℂ)*Z n x e=B e*((Δ x:ℂ)*Z n x e) by ring,norm_mul,show ‖B e‖=|Δ e| by simp [B,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]] at M
  exact (le_of_mul_le_mul_left M Y)
#print axioms bound
end AdS5CFT4.Localization.WallEnvelope
