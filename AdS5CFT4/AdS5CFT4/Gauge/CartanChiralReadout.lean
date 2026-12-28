import AdS5CFT4.Gauge.CartanChiralResponse
import AdS5CFT4.Moduli.D3Newton
/-! Physical unit-charge source readout of the selected three-Cartan
chiral magnetic response. Canonical supergravity A=L a_phys, so
B_can=L B_phys and μ_phys=μ_can/L; the physical current includes
L/(16πG₅). Maxwell (gauge-invariant/covariant) radial flux and the
consistent current obtained by varying the symmetric CS primitive
are kept separate. The distinction is in the fixed stated CS
scheme; arbitrary extra finite Bardeen counterterms are not assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter
open scoped Topology
/-- Same calibrated IIB symmetric Cartan inflow, κ=1/3. The
previously checked Protected.CartanCSVariation supplies the source
calibration; do not rebuild its broad archived dependency closure. -/
def csInflow (L G:ℝ):ℝ:=L^3/(48*Real.pi*G)
def muPhysical (L H q:ℝ):ℝ:=canonicalMu L H q/L
def covariantJ (L H q G B r:ℝ):ℝ:=L/(16*Real.pi*G)*(-originalRadialP L H q (L*B) r)
def consistentJ (L H q G B r:ℝ):ℝ:=L/(16*Real.pi*G)*
  radialSurface (1/3) (L*B) (originalRadialP L H q (L*B) r) (electricPot L H q r) 1
theorem actual_covariant_limit {L H q G B:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (gp:0<G):
    Tendsto (covariantJ L H q G B) atTop
      (𝓝 (3*csInflow L G*muPhysical L H q*B)):=by
  have E:=((flux_uv (B:=L*B) lp hp qp).neg.const_mul (L/(16*Real.pi*G)))
  have H:L/(16*Real.pi*G)*(-(- (L*B)*canonicalMu L H q))=3*csInflow L G*muPhysical L H q*B:=by
    unfold muPhysical csInflow
    field_simp [lp.ne',gp.ne',Real.pi_ne_zero] <;>ring
  rw [H] at E
  exact E
theorem actual_consistent_limit {L H q G B:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (gp:0<G):
    Tendsto (consistentJ L H q G B) atTop
      (𝓝 (2*csInflow L G*muPhysical L H q*B)):=by
  have A:∀ᶠ r:ℝ in atTop,consistentJ L H q G B r=
      L/(16*Real.pi*G)*(2/3*(L*B)*electricPot L H q r):=by
    filter_upwards [eventually_gt_atTop H] with r hr
    unfold consistentJ radialSurface
    rw [original_radial_flux lp hp qp hr,actual_electricPot lp hp qp (hp.trans hr)]
    ring
  have D:=((electric_uv L H q).const_mul (2/3*(L*B))).const_mul (L/(16*Real.pi*G))
  have E:=D.congr' (A.mono fun r h=>h.symm)
  have H:L/(16*Real.pi*G)*(2/3*(L*B)*canonicalMu L H q)=2*csInflow L G*muPhysical L H q*B:=by
    unfold muPhysical csInflow
    field_simp [lp.ne',gp.ne',Real.pi_ne_zero] <;>ring
  rw [H] at E
  exact E
theorem actual_BZ_difference {L H q G B:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (gp:0<G):
    Tendsto (fun r=>covariantJ L H q G B r-consistentJ L H q G B r) atTop
      (𝓝 (csInflow L G*muPhysical L H q*B)):=by
  have E:=(actual_covariant_limit (B:=B) lp hp qp gp).sub
    (actual_consistent_limit (B:=B) lp hp qp gp)
  have H:3*csInflow L G*muPhysical L H q*B-2*csInflow L G*muPhysical L H q*B=
      csInflow L G*muPhysical L H q*B:=by ring
  rw [H] at E
  exact E
/-- No extra fitted coefficient: the IIB five-form/Einstein flux
normalization used by the independently checked mixed Cartesian anomaly
gives the absolute tree-level transport coefficients. -/
theorem D3_chiral_transport {gs α L G10 G r H q B:ℝ}
    (hg:0<gs) (ha:0<α) (lp:0<L) (ht:0<G10) (gp:0<G) (hr:0<r) (hp:0<H) (qp:0≤q) (N:ℕ)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    Tendsto (covariantJ L H q G B) atTop
      (𝓝 ((N:ℝ)^2/(8*Real.pi^2)*muPhysical L H q*B)) ∧
    Tendsto (consistentJ L H q G B) atTop
      (𝓝 ((N:ℝ)^2/(12*Real.pi^2)*muPhysical L H q*B)):=by
  have H0:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha lp ht gp hr N flux iib red
  have E:csInflow L G=(N:ℝ)^2/(24*Real.pi^2):=by
    calc csInflow L G=(Real.pi*L^3/(8*G))/(6*Real.pi^2):=by unfold csInflow;field_simp [gp.ne',Real.pi_ne_zero] <;>ring
         _=_:=by rw [H0];ring
  have A:=actual_covariant_limit (B:=B) lp hp qp gp
  have C:=actual_consistent_limit (B:=B) lp hp qp gp
  rw [E] at A C
  have E1:3*((N:ℝ)^2/(24*Real.pi^2))*muPhysical L H q*B=(N:ℝ)^2/(8*Real.pi^2)*muPhysical L H q*B:=by ring
  have E2:2*((N:ℝ)^2/(24*Real.pi^2))*muPhysical L H q*B=(N:ℝ)^2/(12*Real.pi^2)*muPhysical L H q*B:=by ring
  rw [E1] at A
  rw [E2] at C
  exact ⟨A,C⟩
/-- A constant gauge-potential shift leaves the actual electric field
and hence the Maxwell normal momentum p alone. The symmetric consistent
surface coefficient changes by its local Bardeen–Zumino source term.
Our physical μ is defined in the regular horizon gauge A_t(H)=0. -/
theorem consistent_contact_shift (κ B p b c:ℝ):
    radialSurface κ B p (b+c) 1=radialSurface κ B p b 1-κ*B*c:=by
  unfold radialSurface;ring
#print axioms consistent_contact_shift
#print axioms actual_covariant_limit
#print axioms actual_consistent_limit
#print axioms D3_chiral_transport
end AdS5CFT4.Gauge.CartanChiral
