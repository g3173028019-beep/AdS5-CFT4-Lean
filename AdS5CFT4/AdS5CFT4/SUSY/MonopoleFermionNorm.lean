import AdS5CFT4.SUSY.MonopoleFermionGram
import AdS5CFT4.SUSY.MonopoleBrokenModes
/-! Selected broken magnetic PS mode norm. Cartesian completeness
and the global change of variables for an arbitrary Cartesian
connection are not assumed. This is the angular-independent
squared norm of the explicit reduced tensor with the spherical
radial measure, and its genuinely integrable analytic profile. -/
noncomputable section
open Matrix BigOperators MeasureTheory Set
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open AdS5CFT4.Moduli.SU2Monopole
open AdS5CFT4.Moduli.D3BornInfeld (Vec)
def spinNorm(v:V32):ℝ:=∑i,Complex.normSq (v i)
lemma spinNorm_dot(v:V32):(spinNorm v:ℂ)=star v ⬝ᵥ v:=by
 unfold spinNorm dotProduct
 push_cast
 apply Finset.sum_congr rfl;intro i _
 exact Complex.normSq_eq_conj_mul_self
lemma spinNorm_nonneg(v:V32):0≤spinNorm v:=Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
lemma spinNorm_positive {v:V32}(nz:v≠0):0<spinNorm v:=by
 by_contra! h
 have H:=le_antisymm h (spinNorm_nonneg v)
 apply nz
 ext i
 have E:Complex.normSq (v i)≤spinNorm v:=Finset.single_le_sum (f:=fun j=>Complex.normSq (v j)) (fun j _=>Complex.normSq_nonneg _) (Finset.mem_univ i)
 rw [H] at E
 exact Complex.normSq_eq_zero.mp (le_antisymm E (Complex.normSq_nonneg _))
lemma magneticGrad_norm(w:Fin 3→ℝ)(v:V32):
 spinNorm (magneticGrad w *ᵥ v)=(∑i:Fin 3,(w i)^2)*spinNorm v:=by
 apply Complex.ofReal_injective
 push_cast
 rw [spinNorm_dot,spinNorm_dot,Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    magneticGrad_gram,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
lemma norm_two(v:V32):spinNorm ((2:ℂ) • v)=4*spinNorm v:=by
 unfold spinNorm
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 simp [Complex.normSq_mul,show Complex.normSq (2:ℂ)=4 by norm_num [Complex.normSq_apply]]
lemma actual_broken_mode {v r:ℝ}(vp:0<v)(rp:0<r)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(a:Fin 3)
 (ε:monopoleBroken):
 variation v 1 0 r n a *ᵥ left ε.val.val=(2:ℂ) • (magneticGrad (fun i=>dyonD v 1 r n i a) *ᵥ left ε.val.val):=by
 rw [actual_factor vp (by norm_num) rp n nn,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,broken_full ε.val ε.prop]
 change magneticGrad _ *ᵥ (left ε.val.val- -left ε.val.val)=_
 rw [sub_neg_eq_add,←two_smul ℂ,Matrix.mulVec_smul]
def modeDensity(v r:ℝ)(n:Vec)(ε:monopoleBroken):ℝ:=
 ∑a:Fin 3,spinNorm (variation v 1 0 r n a *ᵥ left ε.val.val)
theorem measured_density {v r:ℝ}(vp:0<v)(rp:0<r)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)
 (ε:monopoleBroken):
 modeDensity v r n ε=4*spinNorm (left ε.val.val)*radialDensity v r:=by
 unfold modeDensity
 simp_rw [actual_broken_mode vp rp n nn, norm_two,magneticGrad_norm]
 have H:(∑a:Fin 3,4*((∑i:Fin 3,(dyonD v 1 r n i a)^2)*spinNorm (left ε.val.val)))=
  4*spinNorm (left ε.val.val)*frob (baseD v r n):=by
  unfold frob
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro a _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [dyonD]
  ring
 rw [H,baseD_tensor rp n nn,radial_frob nn];rfl
theorem radial_integrable {v:ℝ}(vp:0<v)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(ε:monopoleBroken):
 IntegrableOn (fun r=>4*Real.pi*r^2*modeDensity v r n ε) (Ioi 0):=by
 have h:=integrableOn_Ioi_deriv_of_nonneg (boundary_right_cont vp)
    (fun r hr=>actual_boundary_jet vp hr) (fun r _=>density_nonneg v r) (PSBoundary_infty vp)
 have J:=h.const_mul (16*Real.pi*spinNorm (left ε.val.val))
 refine IntegrableOn.congr_fun J ?_ measurableSet_Ioi
 intro r hr
 dsimp only
 rw [measured_density vp hr n nn]
 ring
theorem radial_norm {v:ℝ}(vp:0<v)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(ε:monopoleBroken):
 (∫r in Ioi (0:ℝ),4*Real.pi*r^2*modeDensity v r n ε)=16*Real.pi*v*spinNorm (left ε.val.val):=by
 calc
  _=∫r in Ioi (0:ℝ),(16*Real.pi*spinNorm (left ε.val.val))*(r^2*radialDensity v r):=by
   apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
   dsimp only
   rw [measured_density vp hr n nn];ring
  _=_:=by rw [integral_const_mul,measured_total_radial_energy vp];ring
#print axioms measured_density
#print axioms radial_integrable
#print axioms radial_norm
end AdS5CFT4.SUSY.IIBSpin.Dyon
