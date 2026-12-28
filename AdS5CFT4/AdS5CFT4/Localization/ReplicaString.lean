import AdS5CFT4.Localization.ReplicaBlackHole
/-! # F1 probe on a genuine smooth n-replica family
A string at one point of H³ stretches from its bolt to the UV regulator.
The counterterm is its true induced proper length at the cutoff, not
chosen a posteriori to remove the n derivative. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ReplicaString
open ReplicaBlackHole
def determinant (n r : ℝ) := f (mass (H n)) r * (f (mass (H n)) r)⁻¹
def action (u n R : ℝ) := (u/(2*π))*∫ r in H n..R,∫_ in (0:ℝ)..(2*π*n),√(determinant n r)
def boundary (u n R : ℝ) := (u/(2*π))*(2*π*n)*√(f (mass (H n)) R)
theorem finite {n R : ℝ} (n0 : 0<n) (C : H n<R) (u : ℝ) :
    action u n R= n*u*(R-H n) := by
  have I : (∫ r in H n..R,∫_ in (0:ℝ)..(2*π*n),√(determinant n r))=
    ∫_ in H n..R,(2*π*n) := by
    apply intervalIntegral.integral_congr_Ioo_of_le C.le;intro r hr;dsimp only
    simp [determinant,(exterior n0 hr.1).ne']
  rw [action,I,intervalIntegral.integral_const,smul_eq_mul];field_simp [pi_ne_zero] <;> ring
private theorem convergence {n : ℝ} (n0 : 0<n) :
    Tendsto (fun R ↦R-√(f (mass (H n)) R)) atTop (𝓝 0) := by
  let m:=mass (H n)
  let g:=fun x : ℝ ↦ x*(1+m*x^2)/(1+√(1-x^2-m*x^4))
  have P : ContinuousAt g 0 := by unfold g;fun_prop (disch:=norm_num)
  have T:=P.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ));simp only [g,zero_mul,zero_div] at T
  apply T.congr';filter_upwards [eventually_gt_atTop (H n)] with R hR
  have r0:=(hpos n0).trans hR;have pos:=exterior n0 hR
  have E : 1-(R⁻¹)^2-m*(R⁻¹)^4=f m R/R^2 := by unfold f;field_simp [r0.ne'] <;> ring
  rw [Function.comp_apply,E,sqrt_div pos.le,sqrt_sq r0.le]
  have D:=(Real.sq_sqrt pos.le)
  have a : 0<1+√(f m R)/R := by positivity
  have b : 0<R+√(f m R) := by positivity
  change R⁻¹*(1+m*(R⁻¹)^2)/(1+√(f m R)/R)=R-√(f m R)
  field_simp [a.ne',b.ne',r0.ne']
  have E2 : (√(f m R))^2*R^2 = R^4-R^2-m := by rw [D];unfold f;field_simp [r0.ne'];ring
  nlinarith only [E2]

def logReplica (u n : ℝ) := n*u*H n
theorem renormalized {n : ℝ} (n0 : 0<n) (u : ℝ) :
    Tendsto (fun R ↦-(action u n R-boundary u n R)) atTop (𝓝 (logReplica u n)) := by
  have T:=((convergence n0).const_sub (H n)).const_mul (n*u)
  simp only [sub_zero] at T;apply T.congr';filter_upwards [eventually_gt_atTop (H n)] with R hr
  rw [finite n0 hr,boundary];field_simp [pi_ne_zero];ring
/-- (1−n∂ₙ)log W_n at n=1. No claim that the supersymmetric spherical
matrix integral at n=1 gives ordinary Rényi entropy at every n. -/
def entropy (u : ℝ) := logReplica u 1-deriv (logReplica u) 1
theorem sphere (u : ℝ) : entropy u=u/3 := by
  have D:=((hasDerivAt_id' (1:ℝ)).mul_const u).mul dH
  change HasDerivAt (logReplica u) ((1*u)*H 1+(1*u)*(-(1/3))) 1 at D
  rw [entropy,D.deriv,logReplica,one];ring
#print axioms renormalized
#print axioms sphere
end AdS5CFT4.Localization.ReplicaString

