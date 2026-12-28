import AdS5CFT4.Protected.IIBExternalKineticSplit
import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
import AdS5CFT4.Protected.IIBInternalHarmonicNorm
import AdS5CFT4.Moduli.D3Newton
/-! Actual unnormalized sphere measure of the selected external G3
scalar harmonic. Its stereographic definition dropped a factor 2^k;
that factor is explicitly retained in the norm. The same real round
chart is embedded into the actual complex Euclidean three-coordinate
sphere used in the measured harmonics. The canonical action prefactor
is the independent IIB G3 input −|G|²/(32πG10); the result concerns
only the positive coefficient of the original second-order kinetic
term, not diagonal first-order boundary canonical normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR
open MeasureTheory Real Complex
open scoped BigOperators ComplexConjugate
def cartStereo(y:Chart):Fin 6→ℝ:=![(stereo y).1,(stereo y).2 0,(stereo y).2 1,(stereo y).2 2,(stereo y).2 3,(stereo y).2 4]
def complexStereo(y:Chart):RoundFive.T:=WithLp.toLp 2
 ![(cartStereo y 0:ℂ)+Complex.I*cartStereo y 1,(cartStereo y 2:ℂ)+Complex.I*cartStereo y 3,
   (cartStereo y 4:ℂ)+Complex.I*cartStereo y 5]
lemma actual_stereo_norm(y:Chart):‖complexStereo y‖^2=1:=by
 rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 3=>ℂ)]
 have H:=stereo_unit y
 unfold ep δdot at H
 simp only [Fin.sum_univ_five] at H
 unfold complexStereo cartStereo
 norm_num [Fin.sum_univ_three,Complex.sq_norm,normSq_apply] <;>linarith
def stereoPoint(y:Chart):RoundFive.S:=⟨complexStereo y,mem_sphere_zero_iff_norm.mpr (by
 have h:=actual_stereo_norm y
 nlinarith [norm_nonneg (complexStereo y)])⟩
def polar:RoundFive.Six:=![0,1,Complex.I,0,0,0]
def polarBar:RoundFive.Six:=![0,1,-Complex.I,0,0,0]
def selectedGlobal(k:ℕ)(s:RoundFive.S):ℂ:=(RoundFive.harmonic polar s/2)^k
lemma chart_den(y:Chart):denominator y=(den y:ℂ):=by
 rw [den_real];unfold den δdot;congr 1;simp [pow_two]
lemma chart_polar(y:Chart):RoundFive.harmonic polar (stereoPoint y)=2*numerator y/denominator y:=by
 unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 polar stereoPoint complexStereo cartStereo numerator zc
 norm_num [Fin.sum_univ_succ,stereo,chart_den]
 push_cast
 ring
/-- Global actual sphere field restricts to the same original selected
stereographic polynomial, including the factor 2^k in its definition. -/
theorem selected_global_read(k:ℕ)(y:Chart):selectedGlobal k (stereoPoint y)=selectedY k y:=by
 unfold selectedGlobal selectedY term invPower
 rw [chart_polar]
 have E:2*numerator y/denominator y/2=numerator y*(denominator y)⁻¹:=by ring
 rw [E,mul_pow]
lemma polar_null:RoundFive.scalar polar polar=0:=by norm_num [polar,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
lemma polarBar_null:RoundFive.scalar polarBar polarBar=0:=by norm_num [polarBar,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
lemma polar_pair:RoundFive.scalar polar polarBar=2:=by norm_num [polar,polarBar,RoundFive.scalar,Fin.sum_univ_succ,Complex.I_sq]
lemma polar_conjugate(s:RoundFive.S):RoundFive.harmonic polarBar s=conj (RoundFive.harmonic polar s):=by
 unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 polar polarBar
 simp [Fin.sum_univ_succ]
lemma scalar_measure(k:ℕ):
 (∫s:RoundFive.S,normSq (RoundFive.harmonic polar s)^k ∂RoundFive.angular)=2*π^3/((k:ℝ)+1)/(k+2):=by
 have E:=RoundFive.two_null polar polarBar polar_null polarBar_null k
 have C (z:ℂ):z*conj z=(normSq z:ℂ):=by rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [polar_conjugate,polar_pair,←mul_pow,C,←Complex.ofReal_pow] at E
 rw [integral_complex_ofReal] at E
 have H:(∫s:RoundFive.S,normSq (RoundFive.harmonic polar s)^k ∂RoundFive.angular)=RoundFive.sphereTwo k*2^k:=by exact_mod_cast E
 rw [H,RoundFive.sphereTwo]
 field_simp [show (2:ℝ)^k≠0 by positivity,show 0<(k:ℝ)+1 by positivity,show 0<(k:ℝ)+2 by positivity] <;>ring
def externalAngularNorm(k:ℕ):ℝ:=∫s:RoundFive.S,normSq (selectedGlobal k s) ∂RoundFive.angular
lemma norm_selected(k:ℕ)(s:RoundFive.S):normSq (selectedGlobal k s)=normSq (RoundFive.harmonic polar s)^k/(4:ℝ)^k:=by
 unfold selectedGlobal
 rw [map_pow normSq,map_div₀,show normSq (2:ℂ)=4 by norm_num,div_pow]
theorem external_measured_norm(k:ℕ):externalAngularNorm k=2*π^3/((4:ℝ)^k*((k:ℝ)+1)*(k+2)):=by
 unfold externalAngularNorm
 simp_rw [norm_selected]
 rw [integral_div,scalar_measure]
 field_simp [show (4:ℝ)^k≠0 by positivity,show 0<(k:ℝ)+1 by positivity,show 0<(k:ℝ)+2 by positivity] <;>ring
def externalKinetic(L G10:ℝ)(k:ℕ):ℝ:=L^4*(L^5*externalAngularNorm k)/(32*π*G10)
theorem external_kinetic_positive{L G10:ℝ}(hL:0<L)(h10:0<G10)(k:ℕ):0<externalKinetic L G10 k:=by
 unfold externalKinetic;rw [external_measured_norm];positivity
theorem external_kinetic_coefficient{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(k:ℕ):
 externalKinetic L G10 k=L^4/(16*π*G5*(4:ℝ)^k*((k:ℝ)+1)*(k+2)):=by
 have H: G5=G10/(π^3*L^5):=(AdS5CFT4.Moduli.EHZeroMode_iff_newton hL h10 h5).mp eh
 unfold externalKinetic;rw [external_measured_norm,H]
 field_simp [h10.ne',hL.ne',Real.pi_ne_zero,show (4:ℝ)^k≠0 by positivity,show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity] <;>ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.selected_global_read
#print axioms AdS5CFT4.Protected.KK.ThreeForm.external_measured_norm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.external_kinetic_positive
#print axioms AdS5CFT4.Protected.KK.ThreeForm.external_kinetic_coefficient
