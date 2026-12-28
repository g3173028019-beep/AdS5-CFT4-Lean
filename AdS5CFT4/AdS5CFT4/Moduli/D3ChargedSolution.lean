import AdS5CFT4.Moduli.D3Maxwell

/-! Full charged AdS₅ solution in ingoing gauge. The signed electric
parameter a is half the conserved covariant electric flux before Newton
normalization; Q_metric²=a²/3 is not equal to the boundary charge density.
The equations are solved for arbitrary real a, including negative and zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Filter Set
open scoped Topology

def phi (H a u : ℝ) := a/H^2-a/u^2
def fluxE (a u : ℝ) := 2*a/u^3
def blackF (L m a u : ℝ) := u^2/L^2-m/u^2+a^2/(3*u^4)
def jetF (L m a u : ℝ) := 2*u/L^2+2*m/u^3-4*a^2/(3*u^5)
def jetFF (L m a u : ℝ) := 2/L^2-6*m/u^4+20*a^2/(3*u^6)
def horizonM (L H a : ℝ) := H^4/L^2+a^2/(3*H^2)

theorem electric_gauge (H a : ℝ) {u : ℝ} (hu : 0<u) : HasDerivAt (phi H a) (fluxE a u) u := by
  have h := (hasDerivAt_const u (a/H^2)).sub ((hasDerivAt_const u a).div ((hasDerivAt_id u).pow 2)
    (by simpa using pow_ne_zero 2 hu.ne'))
  apply h.congr_deriv
  simp [Pi.pow_apply,fluxE]; field_simp <;> ring

private theorem inv_power (k : ℕ) (b : ℝ) {u : ℝ} (hu : 0<u) :
    HasDerivAt (fun t : ℝ ↦ b/t^k) (-b*((k:ℝ)*u^(k-1))/(u^k)^2) u := by
  apply ((hasDerivAt_const u b).div ((hasDerivAt_id u).pow k) (by simpa using pow_ne_zero k hu.ne')).congr_deriv
  simp

theorem blackF_jet (L m a : ℝ) {u : ℝ} (hu : 0<u) :
    HasDerivAt (blackF L m a) (jetF L m a u) u := by
  have h := (((((hasDerivAt_id u).pow 2).div_const (L^2)).sub (inv_power 2 m hu)).add
    ((inv_power 4 (a^2) hu).div_const 3))
  have eq : blackF L m a = fun t ↦ t^2/L^2-m/t^2+(a^2/t^4)/3 := by funext; unfold blackF; ring
  rw [eq]
  apply h.congr_deriv; norm_num [jetF]; field_simp <;> ring

theorem blackF_jet2 (L m a : ℝ) {u : ℝ} (hu : 0<u) :
    HasDerivAt (jetF L m a) (jetFF L m a u) u := by
  have h := ((((hasDerivAt_id u).const_mul 2).div_const (L^2)).add (inv_power 3 (2*m) hu)
    |>.sub ((inv_power 5 (4*a^2) hu).div_const 3))
  have eq : jetF L m a = fun t ↦ 2*t/L^2+2*m/t^3-(4*a^2/t^5)/3 := by funext; unfold jetF; ring
  rw [eq]
  apply h.congr_deriv; norm_num [jetFF]; field_simp <;> ring

theorem charged_Einstein {L u : ℝ} (hL : 0<L) (hu : 0<u) (H m a : ℝ) (i j : Ix) :
    ricci L (blackF L m a) u i j =
      (-4/L^2)*metric L u (blackF L m a u) i j +
      source L u (blackF L m a u) (exF (phi H a) u) i j := by
  rw [genuine_ricci hL hu (fun _ ht ↦ blackF_jet L m a ht) (blackF_jet2 L m a hu),
    show exF (phi H a) u = electric (fluxE a u) from funext₂ (exterior_electric (electric_gauge H a hu)),
    source_components]
  cases i <;> cases j <;> simp [ricciComp,sourceCoeff,metric,mul_ite,jetFF,jetF,blackF,fluxE]
  all_goals try split_ifs
  all_goals field_simp [hL.ne',hu.ne'] <;> ring

theorem Maxwell_and_flux {L u : ℝ} (hL : 0<L) (hu : 0<u) (H a G : ℝ) (f : ℝ→ℝ) :
    (∀b : Ix, divF L f (phi H a) u b=0) ∧
    current L G f (phi H a) u = a/(8*Real.pi*G*L^3) := by
  constructor
  · intro b
    rw [maxwell_components hL hu _ _ _ (fun _ ht ↦ electric_gauge H a ht)]
    have ev : (fun t ↦ -(t/L)^3*fluxE a t) =ᶠ[𝓝 u] (fun _ ↦ -2*a/L^3) := by
      filter_upwards [eventually_gt_nhds hu] with t ht
      unfold fluxE
      field_simp <;> ring
    rw [ev.deriv_eq,deriv_const]; simp
  · rw [current,fiveVol_eq hL hu,show exF (phi H a) u = electric (fluxE a u)
      from funext₂ (exterior_electric (electric_gauge H a hu)),pure_raised]
    simp [electric,fluxE]
    field_simp [hu.ne'] <;> ring

theorem charged_horizon {L H : ℝ} (hL : 0<L) (hH : 0<H) (a : ℝ) :
    blackF L (horizonM L H a) a H=0 ∧ phi H a H=0 ∧
    deriv (blackF L (horizonM L H a) a) H = 4*H/L^2-2*a^2/(3*H^5) := by
  rw [(blackF_jet L (horizonM L H a) a hH).deriv]
  simp [blackF,horizonM,phi,jetF]
  constructor <;> field_simp <;> ring

#print axioms charged_Einstein
#print axioms Maxwell_and_flux
end AdS5CFT4.Moduli.Charge
