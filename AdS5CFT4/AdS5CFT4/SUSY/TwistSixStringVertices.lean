import AdS5CFT4.SUSY.TwistSixOffDiagonalRow

/-! # The mixed 2222/2233 flat-space R⁴ residues at twist six
Strip the common ζ(3)λ⁻³ᐟ²/c. In the unit external normalization the tree
supergravity numerators are 8 and 12. The flat-space prefactor
(Σ−1)₃/4 of Drummond–Nandan–Paul–Rigatos, arXiv:1907.00992 (3.21),
gives the constant vertices 120 and 360. The oriented double-pole
signs differ; the remaining absolutely integrable contours coincide. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open Hahn BetaContour PositiveBlock AdS4CFT3.MellinContactDoubleFourier

def flat (sumHalf gravNumerator:ℝ):=(sumHalf-1)*sumHalf*(sumHalf+1)/4*gravNumerator
def sing (V:ℝ):ℂ:=(V:ℂ)⁻¹^2*∫y,W 3 2 (log V) y
def sing22 (V:ℝ):ℂ:= -(flat 4 8:ℝ)*sing V
def sing23 (V:ℝ):ℂ:= (flat 5 12:ℝ)*sing V

theorem vertices:flat 4 8=120 ∧ flat 5 12=360:=by norm_num [flat]

theorem beta_product {V:ℝ}(v:0<V)(x:ℝ):
    profile 3 2 x*profile 2 3 (x+log V)=((V^2*eu 5 (1-V) x:ℝ):ℂ):=by
  change profile ((3:ℕ):ℝ) ((2:ℕ):ℝ) x*profile ((2:ℕ):ℝ) ((3:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1
  let d:=1-(1-V)*sigmoid x
  have n:d≠0:=by have h:=sigmoid_lt_one x;have p:=mul_pos v (sigmoid_pos x);unfold d;exact (by linarith:0<1-(1-V)*sigmoid x).ne'
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log v]
  have T:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by rw [S];apply (eq_div_iff n).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ n];unfold d;ring
  unfold eu density;rw [T,S];change _=V^2*(sigmoid x^5*(1-sigmoid x)^5/d^5)
  field_simp [n] <;>ring

theorem actual {V:ℝ}(v:0<V)(h:V≤1):sing V=(32/35:ℂ)*(series 5 (1-V):ℝ):=by
  have E:=eu_int 4 (sub_nonneg.mpr h) (by linarith:1-V<1);norm_num at E
  unfold sing;change (V:ℂ)⁻¹^2*wave 3 2 (log V)=_
  rw [glued (by norm_num) (by norm_num)];unfold glu;simp_rw [beta_product v]
  rw [show (∫x,(V^2*eu 5 (1-V) x:ℝ):ℂ)=((V^2*(∫x,eu 5 (1-V) x):ℝ):ℂ) by rw [←integral_const_mul];exact integral_ofReal,E]
  norm_num [mass,show (5:ℝ)=((4:ℕ):ℝ)+1 by norm_num,show (10:ℝ)=((9:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr v.ne'] <;>ring

theorem original_rows {V:ℝ}(v:0<V)(h:V≤1):
    sing22 V= -(768/7:ℂ)*(series 5 (1-V):ℝ) ∧ sing23 V=(2304/7:ℂ)*(series 5 (1-V):ℝ):=by
  rw [sing22,sing23,vertices.1,vertices.2,actual v h];push_cast;constructor <;>ring

#print axioms actual
#print axioms original_rows
end AdS5CFT4.SUSY.MixedString
