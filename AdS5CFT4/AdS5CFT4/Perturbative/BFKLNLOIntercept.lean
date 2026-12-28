import AdS5CFT4.Perturbative.BFKLNLOZeroSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Exact selected zero-spin NLO BFKL intercept in DRED.
Source hep-ph/0208220v3 Eq.(19)–(24): homogeneous forward
kernel eigenvalue and physical regularization scheme are inputs.
Polygamma at 1/2 is evaluated by its absolutely convergent Euler
series and the corrected Φ series above. χ(0,1/2)=4 log 2 is the
independently checked LL intercept in this project (its broad old
proof closure is not rebuilt). No all-order Regge maximum claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real Filter
open scoped Topology

def halfTerm (n : ℕ) : ℝ := 1/((n:ℝ)+1/2)^3
theorem half_odd (n : ℕ) : halfTerm n=8*zTerm 3 (2*n) := by
  unfold halfTerm zTerm;push_cast
  have H:0<(n:ℝ)+1/2:=by positivity
  rw [show 2*(n:ℝ)+1=2*((n:ℝ)+1/2) by ring]
  field_simp [H.ne'];ring
theorem even_term (n : ℕ) : zTerm 3 (2*n+1)=(1/8)*zTerm 3 n := by
  unfold zTerm;push_cast
  have H:0<(n:ℝ)+1:=by positivity
  rw [show 2*(n:ℝ)+1+1=2*((n:ℝ)+1) by ring]
  field_simp [H.ne'];ring

theorem half_sum : HasSum halfTerm (7*zeta 3) := by
  have Z:=zsum (by norm_num : 1<3)
  have E:=Z.comp_injective (i:=fun n:ℕ=>2*n) (fun a b h=>by dsimp at h;omega)
  have O:=Z.comp_injective (i:=fun n:ℕ=>2*n+1) (fun a b h=>by dsimp at h;omega)
  have T:=tsum_even_add_odd E O
  simp_rw [even_term,tsum_mul_left] at T
  have V:(∑'n,zTerm 3 (2*n))=(7/8)*zeta 3 := by unfold zeta;linarith
  have H:=E.hasSum.mul_left (8:ℝ)
  change HasSum (fun n=>8*zTerm 3 (2*n)) (8*∑' n,zTerm 3 (2*n)) at H
  rw [show (8:ℝ)*(∑'n,zTerm 3 (2*n))=7*zeta 3 by rw [V];ring] at H
  exact H.congr_fun (fun n=>half_odd n)

def psiSecond : ℝ := -2*∑'n,halfTerm n
theorem psiSecond_value : psiSecond= -14*zeta 3 := by
  unfold psiSecond;rw [half_sum.tsum_eq];ring

def chi0 : ℝ := 4*Real.log 2
def delta0 : ℝ := psiSecond+psiSecond+6*zeta 3-2*zeta 2*chi0-4*phi0

theorem delta_value :
    delta0= -22*zeta 3-8*zeta 2*Real.log 2+8*P := by
  rw [delta0,psiSecond_value,phi0_actual,chi0];ring

theorem zeta_pos {s : ℕ} (H : 1<s) : 0<zeta s := by
  unfold zeta
  exact (show 0<zTerm s 0 by unfold zTerm;positivity).trans_le
    ((zsum H).le_tsum 0 (fun n _=>by unfold zTerm;positivity))

theorem correction_negative : delta0<0 := by
  rw [delta_value]
  have H:0<zeta 3:=zeta_pos (by norm_num)
  have J:0<zeta 2:=zeta_pos (by norm_num)
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  linarith [P_bounds.2,mul_pos J L]

def c0 : ℝ := -delta0/chi0

theorem c_positive : 0<c0 :=
  div_pos (neg_pos.mpr correction_negative) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

def jDRED (g : ℝ) : ℝ := 1+4*g*(chi0+g*delta0)
def jDREG (g : ℝ) : ℝ := 1+4*g*(chi0+g*(delta0+chi0/3))

theorem finite_scheme (g : ℝ) :
    jDRED (g+g^2/3)-jDREG g=(8/3)*delta0*g^3+(4/9)*delta0*g^4 := by
  unfold jDRED jDREG;ring

theorem strict_selected_decrease (g : ℝ) (H : g≠0) :
    jDRED g<1+4*g*chi0 := by
  have T:0<g^2:=sq_pos_of_ne_zero H
  unfold jDRED
  nlinarith only [mul_neg_of_pos_of_neg T correction_negative]

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.half_sum
#print axioms AdS5CFT4.Perturbative.Regge.NLO.correction_negative
#print axioms AdS5CFT4.Perturbative.Regge.NLO.finite_scheme
