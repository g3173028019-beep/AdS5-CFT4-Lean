import AdS5CFT4.Moduli.D3GlobalCasimirGeom
/-! Absolute global-AdS energy requires a specified finite renormalization
scheme. This is the real constant-curvature boundary R² finite action on
the static cylinder, with independent lapse and radius variations.
No state-dependent retuning of its coefficient is allowed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.Casimir
open Real Filter Set MeasureTheory Matrix Localized
open scoped Topology BigOperators
abbrev CylI:=Fin 1⊕Fin 3
def cylIndex:CylI→B
  | Sum.inl _=>Black.Bx.t
  | Sum.inr i=>Black.Bx.y i
def cylMass(n R:ℝ):ℝ:=R^2*(2-n^2)
def cylGram(n R:ℝ):Matrix CylI CylI ℝ:=fun i j=>induced R (cylMass n R) R (cylIndex i) (cylIndex j)

theorem cyl_lapse {n R:ℝ}(rp:0<R):Global.F R (cylMass n R) R=n^2:=by
  unfold Global.F cylMass
  field_simp [rp.ne']
  <;>ring

theorem cyl_gram_blocks {n R:ℝ}(rp:0<R):
    cylGram n R=Matrix.fromBlocks ((-n^2)•(1:Matrix (Fin 1) (Fin 1) ℝ))
      0 0 ((R^2)•(1:Matrix (Fin 3) (Fin 3) ℝ)):=by
  ext i j
  rcases i with i|i<;>rcases j with j|j
  · fin_cases i;fin_cases j;simp [cylGram,cylIndex,induced_entries,cyl_lapse rp]
  · fin_cases i;rfl
  · fin_cases j;rfl
  · by_cases h:i=j <;>simp [cylGram,cylIndex,induced_entries,δ,h,Matrix.one_apply]

theorem cyl_density {n R:ℝ}(np:0<n)(rp:0<R):
    sqrt (-(cylGram n R).det)=n*R^3:=by
  rw [cyl_gram_blocks rp,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_smul,
    Matrix.det_one,Matrix.det_one,Fintype.card_fin,Fintype.card_fin]
  convert (sqrt_sq (show 0≤n*R^3 by positivity)) using 2 <;>ring

/-- Per unit coordinate time, integrated against the true unit S³ measure.
The angular curvature is the actual cutoff cylinder Ricci scalar. -/
def finiteAction(c n R:ℝ):ℝ:=∫ _:Global.S3,c*sqrt (-(cylGram n R).det)*
  (boundaryScalar R (cylMass n R) R)^2 ∂Global.area3

theorem finite_action_exact {n R:ℝ}(np:0<n)(rp:0<R)(c:ℝ):
    finiteAction c n R=72*π^2*c*n/R:=by
  unfold finiteAction
  rw [cyl_density np rp,boundary_scalar_actual rp]
  simp [Global.unit3_area,smul_eq_mul]
  field_simp [rp.ne'];ring

theorem lapse_variation {n R:ℝ}(np:0<n)(rp:0<R)(c:ℝ):
    HasDerivAt (fun n=>finiteAction c n R) (72*π^2*c/R) n:=by
  have h:=((hasDerivAt_id n).const_mul (72*π^2*c)).div_const R
  simp only [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds np] with t ht
  simpa using finite_action_exact ht rp c

theorem radius_variation {n R:ℝ}(np:0<n)(rp:0<R)(c:ℝ):
    HasDerivAt (finiteAction c n) (-72*π^2*c*n/R^2) R:=by
  have h:HasDerivAt (fun R:ℝ=>72*π^2*c*n/R) (-72*π^2*c*n/R^2) R:=by
    convert ((hasDerivAt_const R (72*π^2*c*n)).div (hasDerivAt_id R) rp.ne') using 1
    · rfl
    · simp <;>ring
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds rp] with t ht
  exact finite_action_exact np ht c

/-- Constant-scalar-curvature tensor from the R² metric variation, with
δI=(1/2)∫√|h| T_{ij} δh^{ij}. Scalar derivative terms vanish here. -/
def finiteStress(c n R:ℝ)(i j:B):ℝ:=
  2*c*(2*boundaryScalar R (cylMass n R) R*boundaryRicci R (cylMass n R) R i j-
    (boundaryScalar R (cylMass n R) R)^2*induced R (cylMass n R) R i j/2)

theorem finite_stress_components {n R:ℝ}(np:0<n)(rp:0<R)(c:ℝ):
    finiteStress c n R Black.Bx.t Black.Bx.t/n^2=36*c/R^4∧
    ∀ i:Fin 3,finiteStress c n R (Black.Bx.y i) (Black.Bx.y i)/R^2=12*c/R^4:=by
  unfold finiteStress
  simp only [boundary_scalar_actual rp,boundary_ricci_actual rp,induced_entries,cyl_lapse rp]
  simp [boundaryRicciEntries,δ]
  constructor <;>field_simp [rp.ne',np.ne']<;>ring

/-- Independent lapse/radius derivatives of the genuine finite action agree
with the covariant stress readout, so the energy shift is arbitrary and its
trace vanishes on the static cylinder. -/
theorem finite_variational_agreement {n R:ℝ}(np:0<n)(rp:0<R)(c:ℝ):
    deriv (fun n=>finiteAction c n R) n=2*π^2*R^3*(finiteStress c n R Black.Bx.t Black.Bx.t/n^2)∧
    ∀ i:Fin 3, deriv (finiteAction c n) R=
      -3*2*π^2*n*R^2*(finiteStress c n R (Black.Bx.y i) (Black.Bx.y i)/R^2):=by
  obtain ⟨a,b⟩:=finite_stress_components np rp c
  constructor
  · rw [(lapse_variation np rp c).deriv,a]
    field_simp [rp.ne'];ring
  · intro i
    rw [(radius_variation np rp c).deriv,b i]
    field_simp [rp.ne'];ring

def finiteEnergy(c R:ℝ):ℝ:=∫ _:Global.S3,R^3*finiteStress c 1 R Black.Bx.t Black.Bx.t ∂Global.area3

theorem finite_energy_exact {R:ℝ}(rp:0<R)(c:ℝ):finiteEnergy c R=72*π^2*c/R:=by
  have h:finiteStress c 1 R Black.Bx.t Black.Bx.t=36*c/R^4:=by
    simpa using (finite_stress_components (by norm_num:0<(1:ℝ)) rp c).1
  simp [finiteEnergy,h,Global.unit3_area,smul_eq_mul]
  field_simp [rp.ne'];ring
#print axioms finite_action_exact
#print axioms finite_variational_agreement
#print axioms finite_energy_exact
end AdS5CFT4.Moduli.Global.Casimir
