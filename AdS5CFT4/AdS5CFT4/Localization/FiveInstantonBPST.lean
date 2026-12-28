import AdS5CFT4.Localization.FiveInstantonBound
/-! # Actual unit BPST particle saturates the 5d Hamiltonian
The independent four-dimensional BPST curvature and normalized
charge integral are reused unchanged. The finite-color five-
dimensional Lorentz energy is evaluated on their actual components.
-/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open BPSTConnection
open AdS5CFT4.Protected.Witten (E4)
open TensorTorus (pairBasis)
open AdS4CFT3.OneLoop.Frame (eps)
def bpstMag(r:ℝ)(z:X)(a:Fin 3):Magnetic:=
    fun p↦F r z a (pairBasis p 0) (pairBasis p 1)
theorem bpst_skew{r:ℝ}(hr:0<r)(z:X)(a:Fin 3)(i j:Fin 4):
    F r z a i j= -F r z a j i:=by
  rw [curvature hr,curvature hr,skew a i j];ring
theorem bpst_spatial_star{r:ℝ}(hr:0<r)(z:X)(a:Fin 3):
    spatialStar (bpstMag r z a)=bpstMag r z a:=by
  obtain ⟨H0,H1,H2⟩:=selfdual hr z a
  have H1':F r z a 0 2= -F r z a 1 3:=H1.trans (bpst_skew hr z a 3 1)
  ext p;fin_cases p <;>norm_num [bpstMag,spatialStar,pairBasis] <;> linarith
theorem bpst_sum_squares{r:ℝ}(hr:0<r)(z:X):
    (∑a:Fin 3,bSq (bpstMag r z a))=sumF2 r z/2:=by
  simp only [bSq,bpstMag,curvature hr,mul_pow,←Finset.mul_sum,actual_density hr]
  norm_num [Fin.sum_univ_succ,pairBasis,eta,eps,Fin.ofNat]
  ring
theorem selfdual_wedge(b:Magnetic)(hs:spatialStar b=b):
    TensorTorus.wedge4 b b=bSq b:=by
  have H:=star_actual b b
  rw [hs] at H
  simpa [bSq,gram_actual,pow_two] using H
theorem charge_at_actual{r:ℝ}(hr:0<r)(z:X):
    chargeAt (bpstMag r z)=sumF2 r z/(32*π^2):=by
  unfold chargeAt qColor
  have H(a:Fin 3):TensorTorus.wedge4 (bpstMag r z a) (bpstMag r z a)=bSq (bpstMag r z a):=selfdual_wedge _ (bpst_spatial_star hr z a)
  simp_rw [H]
  rw [←sum_div,bpst_sum_squares hr]
  ring
theorem energy_at_actual{r g:ℝ}(hr:0<r)(hg:g≠0)(z:X):
    energyAt g (fun _ _↦0) (bpstMag r z)=sumF2 r z/(4*g^2):=by
  unfold energyAt
  simp_rw [actual_legendre hg]
  simp [eSq,←sum_div,bpst_sum_squares hr] <;> ring
def bpstOn(r:ℝ)(a:E4):MagneticField 3:=fun x↦bpstMag r (BPSTDictionary.q a x)
theorem bpst_unit{r:ℝ}(hr:0<r)(a:E4):totalCharge (bpstOn r a)=1:=by
  unfold totalCharge bpstOn
  simp_rw [charge_at_actual hr]
  change (∫x:E4,BPSTDictionary.density r a x)=1
  exact BPSTDictionary.unit_charge hr a
theorem bpst_actual_energy{r g:ℝ}(hr:0<r)(hg:0<g)(a:E4):
    totalEnergy g (fun _ _ _↦0) (bpstOn r a)=8*π^2/g^2:=by
  unfold totalEnergy bpstOn
  simp_rw [energy_at_actual hr hg.ne']
  have E(x:E4):sumF2 r (BPSTDictionary.q a x)/(4*g^2)=(1/(4*g^2))*sumF2 r (BPSTDictionary.q a x):=by ring
  simp_rw [E]
  rw [integral_const_mul]
  exact BPSTDictionary.yang_mills hr hg a
theorem actual_particle_saturates{r g:ℝ}(hr:0<r)(hg:0<g)(a:E4):
    totalEnergy g (fun _ _ _↦0) (bpstOn r a)=
      (8*π^2/g^2)*|totalCharge (bpstOn r a)|:=by
  rw [bpst_actual_energy hr hg,bpst_unit hr,abs_one,mul_one]
#print axioms bpst_unit
#print axioms bpst_actual_energy
#print axioms actual_particle_saturates
end AdS5CFT4.Localization.FiveInstanton
