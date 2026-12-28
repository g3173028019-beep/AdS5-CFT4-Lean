import AdS5CFT4.Gauge.ChaosUVTracePoint
/-! # Reconstructed center law of the physical matching determinant
The true regular horizon shoot has scalar data (1,-r) at u=1. Its
Wronskian against the independently normalized UV shot is transported
through the actual centered KS system, including the exact UV response
subtraction. This gives the nonzero affine slope for the resolved IFT.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (f)
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology
attribute [local irreducible] Star.wave Star.waveD Star.profile Star.response Euler.sol HG UG R.eval
theorem horizon_scalar {r:ℂ} {V:X} (H:Law 0 (HG (0,r)) V):
    liftC r 1 (Hwave (0,r) V 1)=(1,-r):=by
  rw [Htip,h_init (0,r) (by norm_num [lam]) H]
  simp [liftC,S0,f] <;>ring
set_option maxHeartbeats 500000 in
theorem evans_star {r src vev:ℂ} {h s:ℝ}
    (H:Law 0 (HG (0,r)) (sol 0 h (HG (0,r)))) (U:Law 1 (UG (0,r) src vev) (sol 1 s (UG (0,r) src vev))):
    Evans h s src vev (0,r)=2/3*((refFor src vev 1).2+r*(refFor src vev 1).1):=by
  let V:=sol 0 h (HG (0,r))
  obtain ⟨c,d,E⟩:=spans (a:=1/2) (b:=1) (by norm_num) (by norm_num) (by norm_num)
    (scalar_center (h_on_shell (by norm_num [Divs]) H) (by norm_num) (by norm_num))
    (lift_cont r (by norm_num) (Hclosed (0,r) V).continuousOn)
  have a:=E (show (1/2:ℝ)∈Icc (1/2:ℝ) 1 by norm_num)
  have b:=E (show (1:ℝ)∈Icc (1/2:ℝ) 1 by norm_num)
  change liftC r (1/2) (Hwave (0,r) V (1/2))=sumRef c d (1/2) at a
  change liftC r 1 (Hwave (0,r) V 1)=sumRef c d 1 at b
  rw [hmatch] at a
  rw [horizon_scalar H] at b
  have z:=UV_span U (show (1/2:ℝ)∈Icc (0:ℝ) (1/2) by norm_num)
  change liftC r (1/2) (Uwave (0,r) src (sol 1 s _) (1/2))=refFor src vev (1/2) at z
  rw [umatch] at z
  have e:=lift_det r (1/2) (horizon h (0,r)) (boundary s src vev (0,r))
  change det (liftC r (1/2) (hstate (0,r) V mid)) (liftC r (1/2) (ustate (0,r) src (sol 1 s (UG (0,r) src vev)) mid))=f ((1/2:ℝ):ℂ)*Evans h s src vev (0,r) at e
  rw [a,z] at e
  have m:=det_sumRef c d src (coeffB src vev) (1/2)
  have m1:=det_sumRef c d src (coeffB src vev) 1
  rw [basis_det (show (1/2:ℝ)∈Ioc 0 1 by norm_num)] at m
  rw [basis_det (show (1:ℝ)∈Ioc 0 1 by norm_num),←b] at m1
  unfold refFor at e
  rw [m] at e
  change det (1,-r) (refFor src vev 1) = _ at m1
  unfold det at m1;norm_num [f] at e m1
  linear_combination -(4/3)*e-(2/3)*m1
theorem pole_at_center (r:ℂ):
    (refFor 0 1 1).2+r*(refFor 0 1 1).1=(r-Star.poleSlope)/Star.profile zero:=by
  unfold refFor sumRef coeffB basis0 basis1 reference Star.poleSlope
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,sub_zero,zero_add,Star.N1]
  field_simp [Star.nonzero_normal] <;>ring
theorem zero_at_center (r:ℂ):
    (refFor 1 0 1).2+r*(refFor 1 0 1).1=(r-Star.zeroSlope)*Star.hv Star.fixedContact:=by
  have b:coeffB 1 0= -Star.fixedContact:=by unfold coeffB Star.fixedContact;rw [Star.response_formula];simp;ring
  unfold refFor sumRef basis0 basis1 reference
  rw [b];simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,one_mul]
  have N: Star.wave 1 0 1-Star.fixedContact*Star.wave 0 1 1≠0:=Star.hv_nz
  unfold Star.zeroSlope Star.hv Star.hd
  field_simp [N] <;>ring
theorem pole_center_law {r:ℂ} {h n:ℝ}
    (H:Law 0 (HG (0,r)) (sol 0 h (HG (0,r)))) (N:Law 1 (UG (0,r) 0 1) (sol 1 n (UG (0,r) 0 1))):
    Evans h n 0 1 (0,r)=(2/(3*Star.profile zero))*(r-Star.poleSlope):=by
  rw [evans_star H N,pole_at_center]
  field_simp [Star.nonzero_normal] <;>ring
theorem zero_center_law {r:ℂ} {h s:ℝ}
    (H:Law 0 (HG (0,r)) (sol 0 h (HG (0,r)))) (A:Law 1 (UG (0,r) 1 0) (sol 1 s (UG (0,r) 1 0))):
    Evans h s 1 0 (0,r)=(2*Star.hv Star.fixedContact/3)*(r-Star.zeroSlope):=by
  rw [evans_star H A,zero_at_center];ring
#print axioms evans_star
#print axioms pole_center_law
#print axioms zero_center_law
end AdS5CFT4.Gauge.Chaos.Detune.Code

