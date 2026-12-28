import AdS5CFT4.Moduli.D3ElectromagneticLegendre
import AdS5CFT4.Moduli.ChargeCovariance
/-! General classical D3 electric-magnetic Hamiltonian covariance
under the actual SL(2,Z) action on the axio-dilaton and real
canonical electric/magnetic vector doublet. The D3 Einstein-frame
tension is invariant. The cross-product term, genuinely present in
the full DBI Legendre transform, is not discarded. No claim of
quantum Montonen–Olive duality or all-loop derivative corrections.
-/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators

theorem square_scaling(k:ℝ)(v:Vec):sq (scale k v)=k^2*sq v:=by unfold sq dot scale;ring

theorem true_cross_shift {y:ℝ}(yp:0<y)(χ:ℝ)(d b:Vec):
    cross (reducedD y χ d b) (scale (sqrt y) b)=cross d b:=by
  funext i
  fin_cases i <;>norm_num [cross,reducedD,scale,chargeShift] <;>field_simp [(sqrt_pos.mpr yp).ne'] <;>ring

theorem true_Einstein_K {y:ℝ}(yp:0<y)(χ:ℝ)(d b:Vec):
    K (reducedD y χ d b) (scale (sqrt y) b)=
      1+sq (chargeShift χ d b)/y+y*sq b+sq (cross d b):=by
  rw [K_cross,true_cross_shift yp]
  unfold reducedD
  rw [square_scaling,square_scaling,inv_pow,sq_sqrt yp.le]
  ring

def vectorPeriod(d b:Vec)(τ:ℍ)(i:Fin 3):ℂ:=(d i:ℂ)-(b i:ℂ)*(τ:ℂ)
def vectorTauSq(d b:Vec)(τ:ℍ):ℝ:=∑ i:Fin 3,Complex.normSq (vectorPeriod d b τ i)/τ.im

theorem actual_tau_quadratic(d b:Vec)(τ:ℍ):
    vectorTauSq d b τ=sq (chargeShift τ.re d b)/τ.im+τ.im*sq b:=by
  unfold vectorTauSq vectorPeriod sq dot chargeShift
  simp [Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  field_simp [τ.im_pos.ne'] <;>ring

def tauHam(τ:ℍ)(d b:Vec):ℝ:=einsteinHam τ.im τ.re d b
theorem actual_tau_ham(τ:ℍ)(d b:Vec):
    tauHam τ d b=sqrt (1+vectorTauSq d b τ+sq (cross d b))-1:=by
  unfold tauHam einsteinHam ham
  rw [true_Einstein_K τ.im_pos,actual_tau_quadratic]
  congr 2;ring

def ED(M:SL(2,ℤ))(d b:Vec):Vec:=fun i=>(M 0 0:ℤ)*d i+(M 0 1:ℤ)*b i
def MB(M:SL(2,ℤ))(d b:Vec):Vec:=fun i=>(M 1 0:ℤ)*d i+(M 1 1:ℤ)*b i

theorem transformed_vector_period(M:SL(2,ℤ))(d b:Vec)(τ:ℍ)(i:Fin 3):
    vectorPeriod (ED M d b) (MB M d b) (M • τ) i=vectorPeriod d b τ i/denom M τ:=by
  let a : ℂ := M 0 0
  let β : ℂ := M 0 1
  let c : ℂ := M 1 0
  let δ : ℂ := M 1 1
  have detZ:M 0 0*M 1 1-M 0 1*M 1 0=1:=by simpa only [Matrix.det_fin_two] using M.det_coe
  have hdet:a*δ-β*c=1:=by unfold a β c δ;exact_mod_cast detZ
  have hd:c*(τ:ℂ)+δ≠0:=by simpa only [ModularGroup.denom_apply,Complex.ofReal_intCast] using denom_ne_zero (M:GL (Fin 2) ℝ) τ
  have hfrac:((M • τ:ℍ):ℂ)=(a*(τ:ℂ)+β)/(c*(τ:ℂ)+δ):=by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply];simp [a,β,c,δ]
  simp only [vectorPeriod,ED,MB,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,hfrac,
    ModularGroup.denom_apply]
  change a*(d i:ℂ)+β*(b i:ℂ)-(c*(d i:ℂ)+δ*(b i:ℂ))*((a*τ+β)/(c*τ+δ))=
    ((d i:ℂ)-(b i:ℂ)*(τ:ℂ))/(c*τ+δ)
  field_simp [hd]
  linear_combination ((d i:ℂ)-(b i:ℂ)*(τ:ℂ))*hdet

theorem vector_tau_invariant(M:SL(2,ℤ))(d b:Vec)(τ:ℍ):
    vectorTauSq (ED M d b) (MB M d b) (M • τ)=vectorTauSq d b τ:=by
  unfold vectorTauSq
  apply Finset.sum_congr rfl;intro i _
  rw [transformed_vector_period,Complex.normSq_div,ModularGroup.im_smul_eq_div_normSq]
  have hn:Complex.normSq (denom M τ)≠0:=(Complex.normSq_pos.mpr (denom_ne_zero _ _)).ne'
  field_simp [hn]

theorem original_cross_invariant(M:SL(2,ℤ))(d b:Vec):cross (ED M d b) (MB M d b)=cross d b:=by
  have detZ:M 0 0*M 1 1-M 0 1*M 1 0=1:=by simpa only [Matrix.det_fin_two] using M.det_coe
  have hdet:((M 0 0:ℤ):ℝ)*((M 1 1:ℤ):ℝ)-((M 0 1:ℤ):ℝ)*((M 1 0:ℤ):ℝ)=1:=by exact_mod_cast detZ
  funext i;fin_cases i
  all_goals norm_num [cross,ED,MB]
  · linear_combination (d 1*b 2-d 2*b 1)*hdet
  · linear_combination (d 2*b 0-d 0*b 2)*hdet
  · linear_combination (d 0*b 1-d 1*b 0)*hdet

theorem exact_Einstein_H_SL2Z(M:SL(2,ℤ))(d b:Vec)(τ:ℍ):
    tauHam (M • τ) (ED M d b) (MB M d b)=tauHam τ d b:=by
  rw [actual_tau_ham,actual_tau_ham,vector_tau_invariant,original_cross_invariant]

/-- The modular invariance applies to the energy actually attained
by the physical electric Legendre inverse on each side. -/
theorem actual_full_D3_SL2Z(M:SL(2,ℤ))(d b:Vec)(τ:ℍ){α:ℝ}(ap:0<α):
    μ3 α*dot (ED M d b) (physicalEFrom (M • τ :ℍ).im (M • τ :ℍ).re (ED M d b) (MB M d b))-
      rawD3 α (M • τ :ℍ).im (M • τ :ℍ).re (physicalEFrom (M • τ :ℍ).im (M • τ :ℍ).re (ED M d b) (MB M d b)) (MB M d b)=
    μ3 α*dot d (physicalEFrom τ.im τ.re d b)-rawD3 α τ.im τ.re (physicalEFrom τ.im τ.re d b) b:=by
  rw [rawD3_exact_legendre (M • τ :ℍ).im_pos ap,rawD3_exact_legendre τ.im_pos ap]
  change μ3 α*tauHam (M • τ) (ED M d b) (MB M d b)=μ3 α*tauHam τ d b
  rw [exact_Einstein_H_SL2Z]
#print axioms actual_tau_ham
#print axioms exact_Einstein_H_SL2Z
#print axioms actual_full_D3_SL2Z
end AdS5CFT4.Moduli.D3BornInfeld
