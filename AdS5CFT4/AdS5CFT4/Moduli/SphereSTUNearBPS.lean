import AdS5CFT4.Moduli.SphereSTUOneThermo
/-! The difference between the BPS reference charge q and the true
nonextremal electric flux a=sqrt(q(q+m)) matters at FIRST order in m.
Gubser--Heckman hep-th/0411001 eqs.20--26 and 33 compare a BPS reference
q with nonextremal excitations; CEJM hep-th/9902195 eq.10 supplies a.
We use the measured energy, area and electric charge on the same
one-charge spherical solution, with no effective string entropy input. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def physicalGap(G L h q:ℝ):ℝ:=L*(excitation G L h q-charge G L h q)
def referenceGap(G L h q:ℝ):ℝ:=L*(excitation G L h q-normK G*q)
def chargeCorrection(L h q:ℝ):ℝ:=q/(aAt L q h+q)
def gapRatio(L h q:ℝ):ℝ:=3/2-chargeCorrection L h q
def entropyRatio(L h q:ℝ):ℝ:=2*Real.pi*sqrt (h^2+q)/(L*(1+(h^2+q)/L^2))

theorem mass_parameter_pos{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0<q):0<mAt L q h:=by
  unfold mAt
  positivity

theorem exact_charge_correction{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0<q):
    (aAt L q h-q)/mAt L q h=chargeCorrection L h q:=by
  have A:0<aAt L q h:=positive_a Lp hp qp
  have M:0<mAt L q h:=mass_parameter_pos Lp hp qp
  have E:aAt L q h^2=q*(mAt L q h+q):=by
    unfold aAt
    rw [sq_sqrt (by positivity)]
  unfold chargeCorrection
  field_simp [M.ne',(add_pos A qp).ne'] <;>nlinarith only [E]

theorem gap_normalization{G L h q:ℝ}(Gp:0<G)(Lp:0<L)(hp:0<h)(qp:0<q):
    physicalGap G L h q=normK G*L*mAt L q h*gapRatio L h q ∧
    referenceGap G L h q=normK G*L*mAt L q h*(3/2) ∧
    entropy G h q=normK G*L*mAt L q h*entropyRatio L h q:=by
  have E:=exact_charge_correction Lp hp qp
  have M:0<mAt L q h:=mass_parameter_pos Lp hp qp
  have E':aAt L q h-q=chargeCorrection L h q*mAt L q h:=(div_eq_iff M.ne').mp E
  constructor
  · unfold physicalGap excitation charge normK gapRatio
    rw [show aAt L q h=q+chargeCorrection L h q*mAt L q h by linarith only [E']]
    ring
  constructor
  · unfold referenceGap excitation
    ring
  · rw [entropy_measured_sqrt hp qp.le]
    unfold mAt entropyRatio
    field_simp [Lp.ne',show 1+(h^2+q)/L^2≠0 by positivity] <;>ring

theorem positive_gap_ratio{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0<q):0<gapRatio L h q:=by
  have A:0<aAt L q h:=positive_a Lp hp qp
  have U:chargeCorrection L h q<1:=by
    unfold chargeCorrection
    exact (div_lt_one (add_pos A qp)).mpr (by linarith)
  unfold gapRatio
  linarith

theorem exact_two_entropy_ratios{G L h q:ℝ}(Gp:0<G)(Lp:0<L)(hp:0<h)(qp:0<q):
    entropy G h q/physicalGap G L h q=entropyRatio L h q/gapRatio L h q ∧
    entropy G h q/referenceGap G L h q=entropyRatio L h q/(3/2):=by
  obtain ⟨P,R,S⟩:=gap_normalization Gp Lp hp qp
  have C:0<normK G*L*mAt L q h:=by unfold normK;positivity [mass_parameter_pos Lp hp qp]
  rw [P,R,S,mul_div_mul_left _ _ C.ne',mul_div_mul_left _ _ C.ne']
  exact ⟨rfl,rfl⟩

theorem at_bps_charge{L q:ℝ}(qp:0<q):aAt L q 0=q:=by
  unfold aAt mAt
  simp only [zero_pow (by decide : 2≠0),zero_add,zero_mul,add_zero]
  rw [←sq,sqrt_sq qp.le]

theorem at_bps_gap_ratio{L q:ℝ}(qp:0<q):gapRatio L 0 q=1:=by
  unfold gapRatio chargeCorrection
  rw [at_bps_charge qp]
  field_simp [qp.ne',show q+q≠0 by linarith]
  <;>ring

theorem at_bps_entropy_ratio(L q:ℝ):
    entropyRatio L 0 q=2*Real.pi*sqrt q/(L*(1+q/L^2)):=by
  simp [entropyRatio]

/-- Genuine limit along any regular path to positive q; this also covers
holding the physical Maxwell charge fixed. The values at h=0 are limits,
not regular-horizon thermodynamic values of the singular BPS geometry. -/
theorem two_ratios_path {G L q:ℝ}(Gp:0<G)(Lp:0<L)(qp:0<q)
    (Q:ℝ→ℝ)(QC:Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 q))
    (pos:∀ᶠ h in 𝓝[>] (0:ℝ),0<Q h):
    Tendsto (fun h=>entropy G h (Q h)/physicalGap G L h (Q h))
       (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi*sqrt q/(L*(1+q/L^2)))) ∧
    Tendsto (fun h=>entropy G h (Q h)/referenceGap G L h (Q h))
       (𝓝[>] (0:ℝ)) (𝓝 ((4*Real.pi/3)*sqrt q/(L*(1+q/L^2)))):=by
  have H:Tendsto (fun h:ℝ=>h) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have pair:=H.prodMk_nhds QC
  have A:ContinuousAt (fun s:ℝ×ℝ=>aAt L s.2 s.1) (0,q):=by
    unfold aAt mAt
    fun_prop
  have B:ContinuousAt (fun s:ℝ×ℝ=>gapRatio L s.1 s.2) (0,q):=by
    unfold gapRatio chargeCorrection
    have D:aAt L q 0+q≠0:=by rw [at_bps_charge qp];linarith
    fun_prop (disch:=exact D)
  have C:ContinuousAt (fun s:ℝ×ℝ=>entropyRatio L s.1 s.2) (0,q):=by
    unfold entropyRatio
    have D:L*(1+((0:ℝ)^2+q)/L^2)≠0:=by positivity
    fun_prop (disch:=exact D)
  have T:=B.tendsto.comp pair
  have S:=C.tendsto.comp pair
  change Tendsto (fun h=>gapRatio L h (Q h)) _ (𝓝 (gapRatio L 0 q)) at T
  change Tendsto (fun h=>entropyRatio L h (Q h)) _ (𝓝 (entropyRatio L 0 q)) at S
  rw [at_bps_gap_ratio qp] at T
  rw [at_bps_entropy_ratio] at S
  have phys:=S.div T (by norm_num: (1:ℝ)≠0)
  have ref:=S.div_const (3/2)
  simp only [div_one] at phys
  have X:(2*Real.pi*sqrt q/(L*(1+q/L^2)))/(3/2)=(4*Real.pi/3)*sqrt q/(L*(1+q/L^2)):=by ring
  rw [X] at ref
  have hp:∀ᶠ h in 𝓝[>] (0:ℝ),0<h:=self_mem_nhdsWithin
  constructor
  · apply phys.congr'
    filter_upwards [hp,pos] with h hP qP
    exact (exact_two_entropy_ratios Gp Lp hP qP).1.symm
  · apply ref.congr'
    filter_upwards [hp,pos] with h hP qP
    exact (exact_two_entropy_ratios Gp Lp hP qP).2.symm

theorem two_ratios_fixed_parameter{G L q:ℝ}(Gp:0<G)(Lp:0<L)(qp:0<q):
    Tendsto (fun h=>entropy G h q/physicalGap G L h q)
       (𝓝[>] (0:ℝ)) (𝓝 (2*Real.pi*sqrt q/(L*(1+q/L^2)))) ∧
    Tendsto (fun h=>entropy G h q/referenceGap G L h q)
       (𝓝[>] (0:ℝ)) (𝓝 ((4*Real.pi/3)*sqrt q/(L*(1+q/L^2)))):=
  two_ratios_path Gp Lp qp (fun _=>q) tendsto_const_nhds (Filter.Eventually.of_forall (fun _=>qp))

#print axioms exact_charge_correction
#print axioms gap_normalization
#print axioms exact_two_entropy_ratios
#print axioms two_ratios_path
#print axioms two_ratios_fixed_parameter
end AdS5CFT4.Moduli.SphereSTUOne
