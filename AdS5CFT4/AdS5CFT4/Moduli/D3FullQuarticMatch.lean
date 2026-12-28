import AdS5CFT4.Moduli.D3EuclideanFlux
import AdS5CFT4.Moduli.D3DoubleSchwinger
import AdS5CFT4.Moduli.D3ProbeRootMatch

/-! For two independent skew field strengths a,b both independent
calculations give (a²−b²)², not just the one-field B⁴ check.
At (anti)selfdual flux the entire one-loop integrand vanishes and the
entire classical flat-subtracted probe Lagrangian separately vanishes. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open AdS5CFT4.Moduli.Schwinger Real Filter
open scoped Topology BigOperators

def weakTwoStack (N:ℕ) (p:RealSix) (a b z:ℝ) := ∑ n:Fin N,
  twoRoot (sqrt (massSq (displacement (probeStack N p) 0 n.succ))) a b z

theorem double_stack_limit {N:ℕ} {p:RealSix} (hp:p≠0) (a b:ℝ) :
    let M:=sqrt (massSq p)
    Tendsto (fun z↦weakTwoStack N p a b z/z^4) (𝓝[≠] 0)
      (𝓝 ((N:ℝ)*(a^2-b^2)^2/(16*π^2*M^4))) := by
  dsimp only
  have hM : 0<sqrt (massSq p) := sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _↦sq_nonneg (p i))) (massSq_ne_of_nonzero hp).symm)
  have e:=(weak_two_flux hM a b).const_mul (N:ℝ)
  convert e using 1
  · funext z; simp [weakTwoStack,fun n:Fin N↦(charged_mass_sq p n).1]; ring
  · ring

theorem full_probe_limit {gs α C M r:ℝ} (hg:0<gs) (hα:0<α) (hM:0<M) (hr:0<r)
    (N:ℕ) (F:F2) (flux:magneticFiveFlux gs 1 C r=(2*π)^4*α^2*N) :
    let H:=1+C/(2*π*α*M)^4
    Tendsto (fun z↦flatSubtracted (tension3 gs α) H (2*π*α) z F / z^4) (𝓝[≠] 0)
      (𝓝 ((N:ℝ)*invariant F/(16*π^2*M^4))) := by
  dsimp only
  have q:=(quantized_flux_iff_charge hg hr 1 C N).mp flux
  have hh : 0<1+C/(2*π*α*M)^4 := by rw [q]; positivity
  convert euclidean_interaction_limit hh (tension3 gs α) (2*π*α) F using 1
  congr 1; unfold tension3; rw [q]; field_simp <;> ring

theorem two_invariant_duality {gs α C r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r) (N:ℕ)
    {p:RealSix} (hp:p≠0) (a b:ℝ) (flux:magneticFiveFlux gs 1 C r=(2*π)^4*α^2*N) :
    let M:=sqrt (massSq p)
    let H:=1+C/(2*π*α*M)^4
    Tendsto (fun z↦(flatSubtracted (tension3 gs α) H (2*π*α) z (planarF a b)-
      weakTwoStack N p a b z)/z^4) (𝓝[≠] 0) (𝓝 0) := by
  dsimp only
  have hM : 0<sqrt (massSq p) := sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _↦sq_nonneg (p i))) (massSq_ne_of_nonzero hp).symm)
  have e:=full_probe_limit hg hα hM hr N (planarF a b) flux
  dsimp only at e
  rw [invariant_planar] at e
  simpa [sub_div] using e.sub (double_stack_limit (N:=N) hp a b)

theorem exact_probe_null {F:F2} (hn:invariant F=0) {h:ℝ} (hh:0<h) (T k z:ℝ) :
    flatSubtracted T h k z F=0 := by
  have sc : 0≤F.scalar := by unfold F2.scalar; positivity
  have pf : 4*F.pf^2=F.scalar^2 := by rw [(invariant_squares _).1] at hn; nlinarith only [hn]
  have l {d:ℝ} (hd:0<d) : euclideanLag T d (k*z) F= -T*(k*z)^2*F.scalar/2 := by
    have e : 1+d*(k*z)^2*F.scalar+(d*(k*z)^2*F.pf)^2=(1+d*(k*z)^2*F.scalar/2)^2 := by
      linear_combination (norm:=ring_nf) ((d*(k*z)^2)^2/4)*pf
    rw [reduced_lagrangian hd,e,sqrt_sq (by positivity)]; field_simp <;> ring
  rw [flatSubtracted,l hh,l (by norm_num),sub_self]

theorem selfdual_no_interaction (N:ℕ) (p:RealSix) (a b z:ℝ) (h:b=a ∨ b= -a)
    (T k H:ℝ) (hH:0<H) :
    weakTwoStack N p a b z=0 ∧ flatSubtracted T H k z (planarF a b)=0 := by
  have t : ∀s:ℝ,doubleTrace (a*z*s) (b*z*s)=0 := by
    intro s; rw [true_double_spin]; rcases h with rfl|rfl <;> simp [neg_mul]
  constructor
  · simp [weakTwoStack,twoRoot,t]
  · apply exact_probe_null _ hH
    rw [invariant_planar]; rcases h with rfl|rfl <;> simp

#print axioms two_invariant_duality
#print axioms selfdual_no_interaction
end AdS5CFT4.Moduli.Probe4
