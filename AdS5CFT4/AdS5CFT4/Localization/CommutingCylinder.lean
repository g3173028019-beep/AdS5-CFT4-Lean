import AdS5CFT4.Moduli.RootSpectrum
import AdS5CFT4.Moduli.D3GlobalRicci
/-! # Unit cylinder s-wave normalization
The spatial frame is the actual unit quaternion S³ frame supplied by
Moduli.Global.sphere_frame_source. Extend it with a commuting time
direction. Its constant Lorentz metric and actual brackets determine
the product Ricci scalar 6 by Koszul and curvature contraction.
The stipulated four-dimensional conformal scalar coupling is R/6.
We integrate the spatially constant fields and canonical kinetic
normalization, retaining the original commutator quartic potential.
The restriction to zero spatial modes and the later frozen diagonal
background are effective-model choices, not a consistent quantum
truncation of all SYM.
-/
noncomputable section
open MeasureTheory Set Matrix Finset Real
namespace AdS5CFT4.Localization.CommutingCylinder
open Moduli
abbrev Ix := Option (Fin 3)
def metric (i j : Ix):ℝ:=if i=j then if i.isNone then -1 else 1 else 0
def eps (k i j : Ix):ℝ:=match k,i,j with
  | some a,some b,some c => AdS4CFT3.OneLoop.Frame.eps b c a
  | _,_,_ => 0
def bracketC (k i j : Ix):ℝ:=2*eps k i j
def connection (k i j : Ix):ℝ:=
  ∑p:Ix,metric k p/2*(∑l:Ix, (-metric i l*bracketC l j p+
    metric j l*bracketC l p i+metric p l*bracketC l i j))
def ricci (a b : Ix):ℝ :=∑k:Ix,∑l:Ix,(
  connection k k l*connection l b a-
  connection k b l*connection l k a-bracketC l k b*connection k l a)
def scalarCurvature:ℝ:=∑i:Ix,∑j:Ix,metric i j*ricci j i
theorem inverse_metric(i j:Ix):(∑p:Ix,metric i p*metric p j)=if i=j then 1 else 0:=by
  rcases i with (_|i)<;>rcases j with (_|j)
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [metric,Fintype.sum_option,Fin.sum_univ_three]
theorem spatial_bracket (k i j:Fin 3):
    bracketC (some k) (some i) (some j)=
    Global.bracketCoeff (.x k) (.x i) (.x j):=rfl
def sign (i:Ix):ℝ:=if i.isNone then -1 else 1
theorem metric_diagonal_mul(i:Ix)(f:Ix→ℝ):
    (∑j:Ix,metric i j*f j)=sign i*f i:=by
  classical
  rw [Finset.sum_eq_single i]
  · simp [metric,sign]
  · intro b _ h;simp [metric,Ne.symm h]
  · simp

theorem connection_reduced(k i j:Ix):connection k i j=
    sign k/2*(-sign i*bracketC i j k+sign j*bracketC j k i+sign k*bracketC k i j):=by
  unfold connection
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div,metric_diagonal_mul]
  simp_rw [neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,metric_diagonal_mul]

theorem actual_connection(k i j:Ix):connection k i j=eps k i j:=by
  rw [connection_reduced]
  rcases k with (_|k)<;>rcases i with (_|i)<;>rcases j with (_|j)
  all_goals try fin_cases k
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [sign,bracketC,eps,AdS4CFT3.OneLoop.Frame.eps]
theorem actual_ricci(a b:Ix):ricci a b=if a=b ∧ a.isSome then 2 else 0:=by
  unfold ricci
  simp_rw [actual_connection,Fintype.sum_option,Fin.sum_univ_three]
  rcases a with (_|a)<;>rcases b with (_|b)
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals norm_num [bracketC,eps,Fintype.sum_option,Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
theorem actual_scalar_curvature:scalarCurvature=6:=by
  unfold scalarCurvature
  simp_rw [actual_ricci]
  norm_num [metric,Fintype.sum_option,Fin.sum_univ_three]

def volume3:ℝ:=Global.area3.real univ
theorem volume3_eq:volume3=2*Real.pi^2:=Global.unit3_area
theorem volume3_pos:0<volume3:=by rw [volume3_eq];positivity

def scale(g:ℝ):ℝ:=g/sqrt volume3
theorem scale_sq(g:ℝ):(scale g)^2=g^2/volume3:=by unfold scale;rw [div_pow,sq_sqrt volume3_pos.le]
def scalarScale{n:ℕ}(s:ℝ)(X:Scalars n):Scalars n:=fun i↦(s:ℂ)•X i
def totalNorm{n:ℕ}(X:Scalars n):ℝ:=∑i:Fin 6,frobeniusSq (X i)
theorem scaled_norm{n:ℕ}(s:ℝ)(X:Scalars n):totalNorm (scalarScale s X)=s^2*totalNorm X:=by
  unfold totalNorm scalarScale
  simp_rw [frobeniusSq_real_smul,←mul_sum]
theorem scaled_hermitian{n:ℕ}(s:ℝ){X:Scalars n}(H:HermitianScalars X):
    HermitianScalars (scalarScale s X):=
  fun i ↦(H i).smul (by simp [IsSelfAdjoint])
theorem scaled_bracket{n:ℕ}(s:ℝ)(X:Scalars n)(i j:Fin 6):
    bracket (scalarScale s X i) (scalarScale s X j)=((s^2:ℝ):ℂ) • bracket (X i) (X j):=by
  unfold scalarScale bracket
  rw [smul_mul_smul,smul_mul_smul,←smul_sub]
  simp [pow_two,Complex.ofReal_mul]

def commNorm{n:ℕ}(X:Scalars n):ℝ:=∑i:Fin 6,∑j:Fin 6,frobeniusSq (bracket (X i) (X j))
def actualDensity{n:ℕ}(g:ℝ)(X V:Scalars n):ℝ:=
  (totalNorm V-(scalarCurvature/6)*totalNorm X)/(2*g^2)-scalarPotential g X
def integrated{n:ℕ}(g:ℝ)(X V:Scalars n):ℝ:=
  ∫_ : Global.S3,actualDensity g (scalarScale (scale g) X) (scalarScale (scale g) V) ∂Global.area3

/-- Physical overall coefficient and independently measured spatial volume,
rather than a freely chosen matrix-model coupling. -/
theorem actual_integrated{n:ℕ}{g:ℝ}(G:g≠0){X V:Scalars n}(H:HermitianScalars X):
    integrated g X V=(totalNorm V-totalNorm X)/2-(g^2/(4*volume3))*commNorm X:=by
  unfold integrated actualDensity
  rw [integral_const]
  change volume3 • _ = _
  rw [smul_eq_mul,actual_scalar_curvature]
  norm_num only [div_self (by norm_num:(6:ℝ)≠0),one_mul]
  rw [scaled_norm,scaled_norm,scalarPotential_eq_HS _ (scaled_hermitian _ H)]
  simp_rw [scaled_bracket,frobeniusSq_real_smul,←mul_sum]
  unfold commNorm
  rw [scale_sq]
  field_simp [G,volume3_pos.ne']
  <;>ring

#print axioms spatial_bracket
#print axioms actual_scalar_curvature
#print axioms actual_integrated
end AdS5CFT4.Localization.CommutingCylinder
