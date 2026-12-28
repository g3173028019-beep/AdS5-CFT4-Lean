import AdS5CFT4.Gauge.KKNonlinearTInverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.WarpedExternalG3
open AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real Finset
open scoped BigOperators
abbrev Three := X→X→X→ℝ
abbrev External := X→ℝ
/-- E is the oriented external epsilon component with the two
uncontracted labels fixed. This is ordinary 3-index raising. -/
def raw (J:BMat)(H E:Three):ℝ:=
  ∑a:X,∑b:X,∑c:X,∑p:X,∑q:X,∑r:X,
    E a b c*J a p*J b q*J c r*H p q r
lemma raw_scale (J:BMat)(H E:Three)(s:ℝ):raw (s•J) H E=s^3*raw J H E:=by
  unfold raw
  simp only [Matrix.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro c _
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro r _;ring

def star5 (g:BMat)(H E:Three):ℝ:=sqrt |g.det| *raw g⁻¹ H E/6
/-- With purely external H, all three contracted inverse indices in
this (2,5) Hodge component are external. Internal labels are an
oriented ROUND tangent frame (volume factor retained in G10.det). -/
def star10 (g K:BMat)(Δ L:ℝ)(H E:Three):ℝ:=
  let G:=warpedBlock g K Δ L 0
  sqrt |G.det| *raw (fun a b=>G⁻¹ (.inl a) (.inl b)) H E/6

theorem actual_hodge_factor (g K:BMat)(hg:g.det≠0){Δ L:ℝ}(hp:0<Δ)(lp:0<L)(hK:K.det=Δ)(H E:Three):
    star10 g K Δ L H E=(L^5/Δ)*star5 g H E:=by
  have E' : (fun a b=>(warpedBlock g K Δ L 0)⁻¹ (.inl a) (.inl b))=
      (sqrt Δ)⁻¹ • g⁻¹:=by
    funext a b
    simpa only [Matrix.smul_apply,smul_eq_mul] using actual_external_inverse_block g K hg hp hK lp 0 a b
  unfold star10 star5
  dsimp only
  rw [E',raw_scale,actual_warped_block_volume g K hp hK lp 0]
  have h : L^5*sqrt Δ*(sqrt Δ)⁻¹^3=L^5/Δ := by
    field_simp [(sqrt_pos.mpr hp).ne',hp.ne']
    nlinarith [sq_sqrt hp.le]
  calc _=(L^5*sqrt Δ*(sqrt Δ)⁻¹^3)*(sqrt |g.det| *raw g⁻¹ H E/6):=by ring
       _=_:=by rw [h]

def shift(x:External)(i:X)(s:ℝ):External:=fun j=>x j+(if j=i then s else 0)
def extd(P:External→X→X→ℝ)(x:External)(i j k:X):ℝ:=
  deriv (fun s=>P (shift x i s) j k) 0+
  deriv (fun s=>P (shift x j s) k i) 0+
  deriv (fun s=>P (shift x k s) i j) 0
lemma extd_scale(P:External→X→X→ℝ)(a:ℝ)(x:External)(i j k:X):
    extd (fun x μ ν=>a*P x μ ν) x i j k=a*extd P x i j k:=by
  unfold extd
  simp only [deriv_const_mul_field];ring
/-- Constant T on the external patch: K,Δ are fixed at each angular
point, so there is no dropped external ∂T term. Exterior angular
derivative of the internal top form vanishes by dimension. -/
theorem actual_dHodge (g:External→BMat)(hg:∀x,(g x).det≠0)(K:BMat){Δ L:ℝ}(hp:0<Δ)(lp:0<L)(hK:K.det=Δ)
    (H:External→Three)(eps:X→X→Three)(x:External)(i j k:X):
    extd (fun x μ ν=>star10 (g x) K Δ L (H x) (eps μ ν)) x i j k=
      (L^5/Δ)*extd (fun x μ ν=>star5 (g x) (H x) (eps μ ν)) x i j k:=by
  have E : (fun x μ ν=>star10 (g x) K Δ L (H x) (eps μ ν))=
      fun x μ ν=>(L^5/Δ)*star5 (g x) (H x) (eps μ ν):=by
    funext x μ ν;exact actual_hodge_factor (g x) K (hg x) hp lp hK _ _
  rw [E,extd_scale]

abbrev A:=Fin 6
abbrev V:=A→ℝ
def unitAxis (a:A)(i:A):ℝ:=if i=a then 1 else 0
def warp (t y:V):ℝ:=∑a,t a*(y a)^2
def tySq (t y:V):ℝ:=∑a,(t a*y a)^2
def tr (t:V):ℝ:=∑a,t a
/-- Original magnetic F5 coefficient in round sphere volume divided
by L⁴: -U/Δ² with diagonal scalar matrix; input from the original
selfdual uplift F5 (not derived here from Einstein EOM). -/
def magneticDensity(t y:V):ℝ:=(warp t y*tr t-2*tySq t y)/(warp t y)^2
lemma axis_warp(t:V)(a:A):warp t (unitAxis a)=t a:=by
  unfold warp;rw [sum_eq_single a]
  · simp [unitAxis]
  · intro b _ ne;simp [unitAxis,ne]
  · simp
lemma axis_tySq(t:V)(a:A):tySq t (unitAxis a)=t a^2:=by
  unfold tySq;rw [sum_eq_single a]
  · simp [unitAxis]
  · intro b _ ne;simp [unitAxis,ne]
  · simp
lemma actual_axis_flux_ratio(t:V)(a:A)(hp:0<t a):
    magneticDensity t (unitAxis a)=(tr t-2*t a)/t a:=by
  unfold magneticDensity;rw [axis_warp,axis_tySq]
  field_simp [hp.ne'] <;>ring
/-- Actual normalized 3,5-row of either original real NS/RR form
EOM at an axis where the sign is ±. dStar is the exterior part
computed above, G the other form component, constant τ absorbed. -/
lemma normalized_axis (t:V)(a:A){L:ℝ}(lp:0<L)(tp:0<t a)(sg dStar G:ℝ)
    (eq:(L^5/t a)*dStar=sg*L^4*magneticDensity t (unitAxis a)*G):
    dStar=sg*(tr t-2*t a)/L*G:=by
  calc
    dStar=(t a/L^5)*((L^5/t a)*dStar):=by field_simp [lp.ne',tp.ne']
    _=_:=by rw [eq,actual_axis_flux_ratio t a tp];field_simp [lp.ne',tp.ne'] <;>ring
lemma unequal_axis_forces_zero (t:V)(a b:A)(ne:t a≠t b){L:ℝ}(lp:0<L)
    (sg dStar G:ℝ)(sn:sg≠0)(Aeq:dStar=sg*(tr t-2*t a)/L*G)
    (Beq:dStar=sg*(tr t-2*t b)/L*G):G=0:=by
  have H:=Aeq.symm.trans Beq
  have Z:(sg*(tr t-2*t a)/L-sg*(tr t-2*t b)/L)*G=0:=by rw [sub_mul,H,sub_self]
  have F:sg*(tr t-2*t a)/L-sg*(tr t-2*t b)/L≠0:=by
    intro h
    have eq:sg*(tr t-2*t a)=sg*(tr t-2*t b):=by
      apply (div_left_inj' lp.ne').mp
      exact sub_eq_zero.mp h
    have eq':tr t-2*t a=tr t-2*t b:=mul_left_cancel₀ sn eq
    apply ne;linarith
  exact (mul_eq_zero.mp Z).resolve_left F
/-- Original NS/RR (3,5) projected equations in the gauge-free fixed
nonround T background. K_a are the actual regular round-frame
restrictions of T^{-1} at each axis; det K_a=t_a follows from the
already verified general tangent cofactor with det T=1. Orientation
chosen as d*H=+F∧F5, d*F=-H∧F5. -/
theorem physical_external_no_singlet (t:V)(tp:∀a,0<t a){L:ℝ}(lp:0<L)
    (a b:A)(ne:t a≠t b)(g:External→BMat)(hg:∀x,(g x).det≠0)
    (K:A→BMat)(hK:∀c,(K c).det=t c)(H F:External→Three)(eps:X→X→Three)(x:External)
    (ns:∀c:A,∀i j k:X,
      extd (fun z μ ν=>star10 (g z) (K c) (t c) L (H z) (eps μ ν)) x i j k=
        L^4*magneticDensity t (unitAxis c)*F x i j k)
    (rr:∀c:A,∀i j k:X,
      extd (fun z μ ν=>star10 (g z) (K c) (t c) L (F z) (eps μ ν)) x i j k=
        -L^4*magneticDensity t (unitAxis c)*H x i j k):
    H x=0 ∧ F x=0:=by
  have N(c:A)(i j k:X):extd (fun z μ ν=>star5 (g z) (H z) (eps μ ν)) x i j k=
      (1:ℝ)*(tr t-2*t c)/L*F x i j k:=by
    have E:=ns c i j k
    rw [actual_dHodge g hg (K c) (tp c) lp (hK c)] at E
    exact normalized_axis t c lp (tp c) 1 _ _ (by simpa using E)
  have R(c:A)(i j k:X):extd (fun z μ ν=>star5 (g z) (F z) (eps μ ν)) x i j k=
      (-1:ℝ)*(tr t-2*t c)/L*H x i j k:=by
    have E:=rr c i j k
    rw [actual_dHodge g hg (K c) (tp c) lp (hK c)] at E
    exact normalized_axis t c lp (tp c) (-1) _ _ (by simpa using E)
  constructor
  · funext i j k
    exact unequal_axis_forces_zero t a b ne lp (-1) _ _ (by norm_num) (R a i j k) (R b i j k)
  · funext i j k
    exact unequal_axis_forces_zero t a b ne lp 1 _ _ (by norm_num) (N a i j k) (N b i j k)
#print axioms actual_hodge_factor
#print axioms actual_dHodge
#print axioms actual_axis_flux_ratio
#print axioms physical_external_no_singlet
end AdS5CFT4.Moduli.WarpedExternalG3
