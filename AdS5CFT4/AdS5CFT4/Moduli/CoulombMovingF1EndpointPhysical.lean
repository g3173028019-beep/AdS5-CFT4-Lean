import AdS5CFT4.Moduli.CoulombMovingF1EndpointTest
/-! Otherwise arbitrary finite positive D3 sources. The original
harmonic warp near one endpoint makes the true spatial gradient
quadratic-form quotient arbitrarily small on compact supported
regular string-interior tests. This is not a quantization of the
endpoint/horizon or a claimed spectrum of the full interacting W. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingF1
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators

def line {N:ℕ}(P:Fin N→D3Transverse)(i:Fin N)(u:D3Transverse)(r:ℝ):D3Transverse:=
  P i+r•u

def lineH {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(i:Fin N)(u:D3Transverse)(r:ℝ):ℝ:=
  multiWarp h P Q (line P i u r)

theorem line_injective {N:ℕ}(P:Fin N→D3Transverse)(i:Fin N){u:D3Transverse}(un:‖u‖=1):
    Function.Injective (line P i u):=by
  intro a b H
  have E:(a-b)•u=0:=by
    dsimp [line] at H
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel H
  have U:u≠0:=by intro e;rw [e,norm_zero] at un;norm_num at un
  exact sub_eq_zero.mp ((smul_eq_zero.mp E).resolve_right U)

theorem near_endpoint_regular {N:ℕ}(P:Fin N→D3Transverse)(i:Fin N){u:D3Transverse}(un:‖u‖=1):
    ∃ δ:ℝ,0<δ ∧ ∀r∈Ioo 0 δ,line P i u r∉range P:=by
  let S:=((line P i u) ⁻¹' range P) \ ({0}:Set ℝ)
  have F:S.Finite:=((Set.finite_range P).preimage (line_injective P i un).injOn).subset diff_subset
  have H:∀ᶠ r in 𝓝 (0:ℝ),r∉S:=F.isClosed.isOpen_compl.mem_nhds (by simp [S])
  obtain ⟨δ,dp,H⟩:=Metric.eventually_nhds_iff.mp H
  refine ⟨δ,dp,?_⟩
  intro r rmem e
  have Rp:0<r:=rmem.1
  have E:dist r 0<δ:=by rw [Real.dist_eq,sub_zero,abs_of_pos Rp];exact rmem.2
  exact H E ⟨e,by simpa using Rp.ne'⟩

theorem lineH_bound {N:ℕ}{h:ℝ}(h0:0≤h)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
    (hQ:∀j,0<Q j)(i:Fin N){u:D3Transverse}(un:‖u‖=1){r:ℝ}(rp:0<r):
    Q i/r^4≤lineH h P Q i u r:=by
  have E:‖line P i u r-P i‖=r:=by
    rw [show line P i u r-P i=r•u by unfold line;abel,norm_smul,Real.norm_eq_abs,abs_of_pos rp,un,mul_one]
  have L:Q i/‖line P i u r-P i‖^4≤
      ∑j,Q j/‖line P i u r-P j‖^4:=
    single_le_sum (fun j _=>div_nonneg (hQ j).le (by positivity)) (mem_univ i)
  rw [E] at L
  unfold lineH multiWarp
  exact L.trans (le_add_of_nonneg_left h0)

theorem actual_line_inverse_cont {N:ℕ}{h:ℝ}(Np:0<N)(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(hQ:∀j,0<Q j)
    (i:Fin N)(u:D3Transverse)(S:Set ℝ)(reg:∀r∈S,line P i u r∉range P):
    ContinuousOn (fun r=>(lineH h P Q i u r)⁻¹) S:=by
  have H:ContinuousOn (lineH h P Q i u) S:=by
    unfold lineH multiWarp
    apply continuousOn_const.add
    refine continuousOn_finsetSum (f:=fun a:Fin N=>fun r:ℝ=>Q a/‖line P i u r-P a‖^4) univ ?_
    intro a _
    have C:Continuous (fun r:ℝ=>‖line P i u r-P a‖^4):=by unfold line;fun_prop
    exact continuousOn_const.div C.continuousOn (fun r hr=>
      pow_ne_zero 4 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e=>reg r hr ⟨a,e.symm⟩))))
  exact H.inv₀ (fun r hr=>(multiWarp_positive Np h0 P Q hQ _ (reg r hr)).ne')

theorem actual_regular_quotient {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(hQ:∀j,0<Q j)
    (i:Fin N){u:D3Transverse}(un:‖u‖=1){ε:ℝ}(ep:0<ε)
    (reg:∀r∈Icc ε (2*ε),line P i u r∉range P):
    0<kineticMass ε ∧ quotient ε (lineH h P Q i u)≤
      (16*shapeStiffness/(Q i*shapeMass))*ε^2:=by
  apply quotient_bound ep (hQ i) _ (actual_line_inverse_cont Np h0 P Q hQ i u _ reg)
  · intro r hr
    exact inv_nonneg.mpr (multiWarp_positive Np h0 P Q hQ _ (reg r hr)).le
  · intro r hr
    have rp:0<r:=ep.trans_le hr.1
    have Qp:0<Q i/r^4:=by positivity [hQ i]
    have H:=lineH_bound h0 P Q hQ i un rp
    have E: (lineH h P Q i u r)⁻¹≤(Q i/r^4)⁻¹:=
      (inv_le_inv₀ (Qp.trans_le H) Qp).mpr H
    rw [inv_div] at E
    apply E.trans
    apply (div_le_div_iff_of_pos_right (hQ i)).mpr
    have W:=pow_le_pow_left₀ rp.le hr.2 4
    convert W using 1 <;>ring

theorem arbitrarily_small_regular_quotient {N:ℕ}(Np:0<N){h:ℝ}(h0:0≤h)
    (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(hQ:∀j,0<Q j)
    (i:Fin N){u:D3Transverse}(un:‖u‖=1){L c:ℝ}(Lp:0<L)(cp:0<c):
    ∃ ε:ℝ,0<ε ∧ 2*ε<L ∧
      (∀r∈Icc ε (2*ε),line P i u r∉range P) ∧
      0<kineticMass ε ∧ quotient ε (lineH h P Q i u)<c:=by
  obtain ⟨δ,dp,regular⟩:=near_endpoint_regular P i un
  let K:=16*shapeStiffness/(Q i*shapeMass)
  have C:Continuous (fun ε:ℝ=>K*ε^2):=by fun_prop
  have E:∀ᶠ ε in 𝓝 (0:ℝ),K*ε^2<c:=
    C.continuousAt.eventually (Iio_mem_nhds (show K*(0:ℝ)^2<c by simpa using cp))
  obtain ⟨d,dp',small⟩:=Metric.eventually_nhds_iff.mp E
  let ε:=min (min δ L) d/4
  have ep:0<ε:=div_pos (lt_min (lt_min dp Lp) dp') (by norm_num)
  have eδ:2*ε<δ:=by
    have a:4*ε≤δ:=by dsimp [ε];linarith [min_le_left (min δ L) d,min_le_left δ L]
    linarith
  have eL:2*ε<L:=by
    have a:4*ε≤L:=by dsimp [ε];linarith [min_le_left (min δ L) d,min_le_right δ L]
    linarith
  have ed:dist ε 0<d:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos ep]
    have a:4*ε≤d:=by dsimp [ε];linarith [min_le_right (min δ L) d]
    linarith
  have R:∀r∈Icc ε (2*ε),line P i u r∉range P:=
    fun r hr=>regular r ⟨ep.trans_le hr.1,hr.2.trans_lt eδ⟩
  have A:=actual_regular_quotient Np h0 P Q hQ i un ep R
  exact ⟨ε,ep,eL,R,A.1,A.2.trans_lt (small ed)⟩

#print axioms near_endpoint_regular
#print axioms actual_regular_quotient
#print axioms arbitrarily_small_regular_quotient
end AdS5CFT4.Moduli.MovingF1
