import AdS5CFT4.Moduli.D3BIonTransverseDet
/-! Genuine spherical coordinate form of the selected flat dyonic
BIon and its transverse scalar DBI perturbation. The angular
metric and two-form are coordinate-dependent, and the physical
r² sinθ area factor is computed from the actual determinant
before integrating the s-wave. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Matrix Real Set Filter MeasureTheory
open scoped Matrix BigOperators Topology Interval

def diagScale(r θ:ℝ)(i:Ix):ℝ:=Sum.elim (fun _=>1) (fun j=>if j=0 then r else r*sin θ) i
def sphereFrame(r θ:ℝ):Mat:=diagonal (diagScale r θ)
def coordBase(p b d r θ:ℝ):Mat:=
    fromBlocks !![-1,d;-d,1+p^2] 0 0 !![r^2,b*r^2*sin θ;-b*r^2*sin θ,r^2*sin θ^2]
def coordGrad(r θ:ℝ)(w:Tang):Tang:=fun i=>diagScale r θ i*w i
def coordMatrix(p b d r θ ε:ℝ)(w:Tang):Mat:=coordBase p b d r θ+ε^2 • Matrix.vecMulVec (coordGrad r θ w) (coordGrad r θ w)

theorem actual_spherical_base(p b d r θ:ℝ):
    coordBase p b d r θ=sphereFrame r θ*bpsBase p b d*sphereFrame r θ:=by
  apply Matrix.ext;intro i j
  simp only [sphereFrame,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i <;>cases j <;>rename_i i j <;>fin_cases i <;>fin_cases j <;>
    norm_num [coordBase,bpsBase,radialMatrix,diagScale,Matrix.fromBlocks] <;>ring

theorem actual_spherical_perturb(p b d r θ ε:ℝ)(w:Tang):
    coordMatrix p b d r θ ε w=sphereFrame r θ*transverseMatrix p b d ε w*sphereFrame r θ:=by
  apply Matrix.ext;intro i j
  simp only [sphereFrame,Matrix.mul_diagonal,Matrix.diagonal_mul,coordMatrix,transverseMatrix,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,coordGrad]
  have h:=congrArg (fun M:Mat=>M i j) (actual_spherical_base p b d r θ)
  simp only [sphereFrame,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  rw [h];ring

theorem actual_spherical_frame_det(r θ:ℝ):(sphereFrame r θ).det=r^2*sin θ:=by
  rw [sphereFrame,Matrix.det_diagonal,Fintype.prod_sum_type]
  norm_num [diagScale,Fin.prod_univ_two];ring

theorem actual_spherical_det(p b d r θ ε:ℝ)(w:Tang):
    -(coordMatrix p b d r θ ε w).det=(r^2*sin θ)^2*(-(transverseMatrix p b d ε w).det):=by
  rw [actual_spherical_perturb,Matrix.det_mul,Matrix.det_mul,actual_spherical_frame_det];ring

def coordLag(T p b d r θ ε:ℝ)(w:Tang):ℝ:=T*(r^2*sin θ-sqrt (-(coordMatrix p b d r θ ε w).det))
theorem actual_spherical_density {θ:ℝ}(hθ:θ∈Icc 0 π)(T p b d r ε:ℝ)(w:Tang):
    coordLag T p b d r θ ε w=r^2*sin θ*transverseLag T p b d ε w:=by
  have P:0≤r^2*sin θ:=mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [coordLag,actual_spherical_det,sqrt_mul (sq_nonneg _),sqrt_sq P]
  unfold transverseLag;ring

def sWave(wt wr:ℝ):Tang:=Sum.elim ![wt,wr] (fun _=>0)
theorem actual_swave_quad(p wt wr:ℝ):quad p (sWave wt wr)= -(1+p^2)*wt^2+wr^2:=by
  norm_num [quad,sWave]

def sphereLag(T p b d r ε wt wr:ℝ):ℝ:=
    ∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,coordLag T p b d r θ ε (sWave wt wr)
theorem true_spherical_action(T p b d r ε wt wr:ℝ):sphereLag T p b d r ε wt wr=
    4*π*r^2*transverseLag T p b d ε (sWave wt wr):=by
  rw [←measuredFlux_actual]
  unfold sphereLag measuredFlux
  apply intervalIntegral.integral_congr;intro φ _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro θ hθ;exact actual_spherical_density hθ T p b d r ε _

def radialQuadratic(T Q r wt wr:ℝ):ℝ:=2*π*T*((r^2+Q^2/r^2)*wt^2-r^2*wr^2)

theorem flux_bps_relation {r:ℝ}(rp:0<r)(b d:ℝ):
    (chargeNorm b d/r^2)^2=(fluxField b r)^2+(fluxField d r)^2:=by
  unfold fluxField
  rw [div_pow,chargeNorm_sq]
  ring

theorem actual_spike_swave_quadratic {r:ℝ}(rp:0<r)(T b d wt wr:ℝ):
    Tendsto (fun ε:ℝ=>(sphereLag T (chargeNorm b d/r^2) (fluxField b r) (fluxField d r) r ε wt wr-
        sphereLag T (chargeNorm b d/r^2) (fluxField b r) (fluxField d r) r 0 wt wr)/ε^2)
      (𝓝[≠]0) (𝓝 (radialQuadratic T (chargeNorm b d) r wt wr)):=by
  let p:=chargeNorm b d/r^2
  have J:= (true_transverse_quadratic (flux_bps_relation rp b d) T (sWave wt wr)).const_mul (4*π*r^2)
  have L:4*π*r^2*(-T*quad p (sWave wt wr)/2)=radialQuadratic T (chargeNorm b d) r wt wr:=by
    rw [actual_swave_quad]
    unfold radialQuadratic p
    field_simp [rp.ne'];ring
  rw [L] at J
  apply J.congr
  intro ε
  rw [true_spherical_action,true_spherical_action];ring
#print axioms actual_spherical_perturb
#print axioms true_spherical_action
#print axioms actual_spike_swave_quadratic
end AdS5CFT4.Moduli.D3BIon.Transverse
