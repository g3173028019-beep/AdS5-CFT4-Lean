import AdS5CFT4.SUSY.FourthMassSphere
import AdS5CFT4.SUSY.FourthMassWard

/-! # An independent 2222 fourth-mass Ward check at finite rank
In the sphere observable remove the true free Barnes contact. After
division by a=4Ns², the entire connected mass derivative agrees at
one loop with the separated-point box inserted into the different
I₄ kernel. This does not assume the integrated Ward identity. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open AdS5CFT4.Localization Localization.MassKernel Localization.MassHessian Localization.MassPairs
open FourthWard IntegratedFrame

theorem free_contact (N:ℕ):W N 0=contact N := by
  have b:=measured_band N 0
  simp only [E₂,E₄,zero_pow (by decide:2≠0),zero_pow (by decide:4≠0),mul_zero,zero_mul,sub_zero,add_zero] at b
  rw [actual,le_antisymm b.2 b.1]
  have p:response N 0=0:=by unfold response; simp [MassAction.insert,MassAction.gap]
  rw [p];ring

theorem linear_limit {N:ℕ}(N0:0<N):Tendsto (fun s:ℝ↦(W N s-contact N)/(4*(N:ℝ)*s^2))
    (𝓝[≠] 0) (𝓝 (-60*((N:ℝ)^2-1)*moment 5)) := by
  let c:ℝ:= -120*moment 5*P N 2
  let e:ℝ:=(420*moment 7+3*(6*moment 3)^2*(N:ℝ)^2)*P N 4
  have Sq:Tendsto (fun s:ℝ↦s^2) (𝓝[≠] 0) (𝓝 0) := by
    have C:Continuous (fun s:ℝ↦s^2):=by fun_prop
    simpa only [zero_pow (by decide:2≠0)] using (C.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have TZ:Tendsto (fun s:ℝ↦(Z₄ N s 0/partition N-contact N)/s^2) (𝓝[≠] 0) (𝓝 c) := by
    have U:Tendsto (fun s:ℝ↦c+e*s^2) (𝓝[≠] 0) (𝓝 c):=by simpa using (tendsto_const_nhds (x:=c)).add (Sq.const_mul e)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
    · filter_upwards [self_mem_nhdsWithin] with s hs
      apply (le_div_iff₀ (sq_pos_of_ne_zero hs)).mpr
      have H:=(measured_band N s).1;unfold E₂ at H;unfold c;linarith only [H]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      apply (div_le_iff₀ (sq_pos_of_ne_zero hs)).mpr
      have H:=(measured_band N s).2;unfold E₂ E₄ at H;unfold c e;linarith only [H]
  have R:=Localization.MassPerturbation.leading N0
  simp only [log_mass_hessian] at R
  have V:Tendsto (fun s:ℝ↦3*(response N s/s^2)^2*s^2) (𝓝[≠] 0) (𝓝 0):=by
    simpa using (((R.pow 2).const_mul 3).mul Sq)
  have Np:0<(N:ℝ):=by exact_mod_cast N0
  have C:c/(4*N)= -60*((N:ℝ)^2-1)*moment 5:=by unfold c;rw [measured_pair_two N0];field_simp;ring
  have T:= (TZ.sub V).div_const (4*(N:ℝ))
  rw [sub_zero,C] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [actual];field_simp [show s≠0 from hs,Np.ne'];ring

theorem fourth_to_sphere {N:ℕ}(N0:0<N) :
    Tendsto (fun s:ℝ↦(iteratedDeriv 4 (fun m↦log (Z N s m)) 0-W N 0)/(4*(N:ℝ)*s^2))
      (𝓝[≠] 0) (𝓝 (iFour (dressing (born N)))) := by
  rw [free_contact,fourth_born];exact linear_limit N0

#print axioms fourth_to_sphere
end AdS5CFT4.SUSY.SphereFourth
