import AdS5CFT4.Perturbative.KonishiLadderOPE

/-! Read the genuine Konishi data from the checked 2222 double short-distance
limit, using source Eq.4.14 as the physical selected-channel OPE input.
The log coefficients, including the finite constant, are uniquely determined
by the actual limits; no fit or substitution of predicted gamma is needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiLadder
open Real Set Filter BES
open scoped Topology

theorem log_poly_unique(A B C:ℝ)
    (H:Tendsto (fun r=>A*(log r)^2+B*log r+C) (𝓝[>] 0) (𝓝 0)):
    A=0 ∧ B=0 ∧ C=0:=by
  have V:Tendsto (fun r:ℝ=>(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have N:∀ᶠ r:ℝ in 𝓝[>] 0, log r≠0:=
    (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (0:ℝ))).mono
      (fun _ h=>ne_of_lt h)
  have U:=H.mul (V.pow 2)
  simp only [zero_mul] at U
  have F:=((tendsto_const_nhds (x:=A)).add (V.const_mul B)).add ((V.pow 2).const_mul C)
  simp only [mul_zero,add_zero,zero_pow (by decide:2≠0)] at F
  have G:Tendsto (fun r=>A+B*(log r)⁻¹+C*((log r)⁻¹)^2) (𝓝[>] 0) (𝓝 0):=by
    apply U.congr'
    filter_upwards [N] with r R
    field_simp <;> ring
  have A0:A=0:=tendsto_nhds_unique F G
  rw [A0] at H
  simp only [zero_mul,zero_add] at H
  have W:=H.mul V
  simp only [zero_mul] at W
  have T:Tendsto (fun r=>B+C*(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=by
    apply W.congr'
    filter_upwards [N] with r R
    field_simp <;> ring
  have J: Tendsto (fun r=>B+C*(log r)⁻¹) (𝓝[>] 0) (𝓝 B):=by
    simpa using (tendsto_const_nhds (x:=B)).add (V.const_mul C)
  have B0:B=0:=tendsto_nhds_unique J T
  rw [B0] at H
  simp only [zero_mul,zero_add] at H
  exact ⟨A0,B0,tendsto_nhds_unique tendsto_const_nhds H⟩

-- Written in ln r, since the actual u=r² and r>0.
def ope1(γ1 α1 r:ℝ):ℝ:=γ1/6*log r+α1/2
def ope2(γ1 γ2 α1 α2 r:ℝ):ℝ:=
  γ1^2/12*(log r)^2+(γ2/6+γ1*α1/2)*log r+α2/2

theorem selected_Konishi_data(γ1 γ2 α1 α2:ℝ)
    (H1:Tendsto (fun r=>F1 r-ope1 γ1 α1 r) (𝓝[>] 0) (𝓝 0))
    (H2:Tendsto (fun r=>F2 r-ope2 γ1 γ2 α1 α2 r) (𝓝[>] 0) (𝓝 0)):
    γ1=3 ∧ γ2= -3 ∧ α1= -1 ∧ α2=7/2+3/2*zeta 3:=by
  have U:=H1.sub physical_one_loop_limit
  simp only [sub_self] at U
  have T:Tendsto (fun r=>0*(log r)^2+(1/2-γ1/6)*log r+(-1/2-α1/2))
      (𝓝[>] 0) (𝓝 0):=by
    apply U.congr'
    exact Eventually.of_forall (fun r=>by unfold ope1;ring)
  obtain ⟨_,X,Y⟩:=log_poly_unique _ _ _ T
  have A:γ1=3:=by linarith
  have B:α1= -1:=by linarith
  have V:=H2.sub physical_two_loop_limit
  simp only [sub_self] at V
  have T2:Tendsto (fun r=>(3/4-γ1^2/12)*(log r)^2+
      (-2-(γ2/6+γ1*α1/2))*log r+(3/4*zeta 3+7/4-α2/2))
      (𝓝[>] 0) (𝓝 0):=by
    apply V.congr'
    exact Eventually.of_forall (fun r=>by unfold ope2;ring)
  obtain ⟨_,X2,Y2⟩:=log_poly_unique _ _ _ T2
  rw [A,B] at X2
  exact ⟨A,by linarith,B,by linarith⟩

-- Same scalar primary in source free-field normalization, divided by its own tree value.
-- a=4g², g²=λ/(16π²).
def normalizedOPEsq(α1 α2 g:ℝ):ℝ:=1+3*α1*(4*g^2)+3*α2*(4*g^2)^2

theorem interaction_readout(γ1 γ2 α1 α2:ℝ)
    (H1:Tendsto (fun r=>F1 r-ope1 γ1 α1 r) (𝓝[>] 0) (𝓝 0))
    (H2:Tendsto (fun r=>F2 r-ope2 γ1 γ2 α1 α2 r) (𝓝[>] 0) (𝓝 0))
    (g:ℝ):
    γ1*(4*g^2)+γ2*(4*g^2)^2=12*g^2-48*g^4 ∧
    normalizedOPEsq α1 α2 g=1-12*g^2+(168+72*zeta 3)*g^4:=by
  obtain ⟨A,B,C,D⟩:=selected_Konishi_data _ _ _ _ H1 H2
  rw [A,B,C,D]
  unfold normalizedOPEsq
  constructor <;> ring

#print axioms log_poly_unique
#print axioms selected_Konishi_data
#print axioms interaction_readout
end AdS5CFT4.Perturbative.KonishiLadder
