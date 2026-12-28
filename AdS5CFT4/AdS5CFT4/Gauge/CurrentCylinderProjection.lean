import AdS5CFT4.Gauge.CurrentCylinderCosMoment
/-! Genuine S³ polar integration of the conformal charge kernel.
Use an endpoint-zero Wronskian of sin((ℓ+1)θ) with sinθ/(c−cosθ)^2
to perform the two angular integrations by parts without a singular
cotangent or an unjustified differentiated infinite sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Protected.GlobalCylinder (gegenOne sine_identity)
def g(c θ:ℝ):ℝ:=sin θ/(D c θ)^2
def gD(c θ:ℝ):ℝ:=cos θ/(D c θ)^2-2*sin θ^2/(D c θ)^3
def gDD(c θ:ℝ):ℝ:=6*sin θ*(1-c*cos θ)/(D c θ)^4-g c θ
def S(k θ:ℝ):ℝ:=sin (k*θ)
def T(k θ:ℝ):ℝ:=cos (k*θ)
def W(c k θ:ℝ):ℝ:=S k θ*gD c θ-k*T k θ*g c θ
lemma D_first(c θ:ℝ):HasDerivAt (D c) (sin θ) θ:=by
  convert (hasDerivAt_const θ c).sub (hasDerivAt_cos θ) using 1 <;> first | rfl | simp
lemma g_first {c:ℝ}(cp:1<c)(θ:ℝ):HasDerivAt (g c) (gD c θ) θ:=by
  have d:D c θ≠0:=(D_pos cp θ).ne'
  convert (hasDerivAt_sin θ).div ((D_first c θ).pow 2) (pow_ne_zero _ d) using 1
  · funext t;simp [g,Pi.pow_apply,Pi.div_apply]
  · unfold gD
    simp only [Pi.pow_apply]
    field_simp [d] <;>ring
lemma g_second {c:ℝ}(cp:1<c)(θ:ℝ):HasDerivAt (gD c) (gDD c θ) θ:=by
  have d:D c θ≠0:=(D_pos cp θ).ne'
  have A:=(hasDerivAt_cos θ).div ((D_first c θ).pow 2) (pow_ne_zero _ d)
  have B:=(((hasDerivAt_sin θ).pow 2).const_mul 2).div ((D_first c θ).pow 3) (pow_ne_zero _ d)
  convert A.sub B using 1
  · funext t;simp [gD,Pi.pow_apply,Pi.div_apply,Pi.sub_apply]
  · unfold gDD g
    simp only [Pi.pow_apply]
    field_simp [d]
    unfold D
    have E:=sin_sq_add_cos_sq θ
    linear_combination (-6*sin θ*(c-cos θ)^2)*E
lemma S_first(k θ:ℝ):HasDerivAt (S k) (k*T k θ) θ:=by
  convert ((hasDerivAt_id θ).const_mul k).sin using 1 <;> first | rfl | (simp [T,id_eq];ring)
lemma T_first(k θ:ℝ):HasDerivAt (T k) (-k*S k θ) θ:=by
  convert ((hasDerivAt_id θ).const_mul k).cos using 1 <;> first | rfl | (simp [S,id_eq];ring)
lemma W_first {c:ℝ}(cp:1<c)(k θ:ℝ):
    HasDerivAt (W c k) (S k θ*(gDD c θ+k^2*g c θ)) θ:=by
  convert ((S_first k θ).mul (g_second cp θ)).sub (((T_first k θ).const_mul k).mul (g_first cp θ)) using 1
  · funext t;rfl
  · ring
lemma S_D_first {c:ℝ}(cp:1<c)(k θ:ℝ):
    HasDerivAt (fun t=>S k t/D c t) (k*T k θ/D c θ-S k θ*g c θ) θ:=by
  convert (S_first k θ).div (D_first c θ) (D_pos cp θ).ne' using 1
  unfold g
  field_simp [(D_pos cp θ).ne'] <;>ring
lemma g_cont {c:ℝ}(cp:1<c):Continuous (g c):=
  continuous_sin.div ((continuous_const.sub continuous_cos).pow 2)
    (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')
lemma gD_cont {c:ℝ}(cp:1<c):Continuous (gD c):=by
  have A:Continuous (D c):=continuous_const.sub continuous_cos
  exact (continuous_cos.div (A.pow 2) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')).sub
    ((continuous_const.mul (continuous_sin.pow 2)).div (A.pow 3) (fun θ=>pow_ne_zero _ (D_pos cp θ).ne'))
lemma gDD_cont {c:ℝ}(cp:1<c):Continuous (gDD c):=by
  have A:Continuous (D c):=continuous_const.sub continuous_cos
  exact (((continuous_const.mul continuous_sin).mul
    (continuous_const.sub (continuous_const.mul continuous_cos))).div (A.pow 4)
      (fun θ=>pow_ne_zero _ (D_pos cp θ).ne')).sub (g_cont cp)
lemma S_cont(k:ℝ):Continuous (S k):=continuous_sin.comp (continuous_const.mul continuous_id)
lemma T_cont(k:ℝ):Continuous (T k):=continuous_cos.comp (continuous_const.mul continuous_id)

theorem angular_primitive {c:ℝ}(cp:1<c)(l:ℕ):
    (∫θ in (0:ℝ)..π,S (l+1) θ*g c θ)=((l:ℝ)+1)*moment c (l+1):=by
  let k:ℝ:=l+1
  have C:Continuous (fun θ=>k*T k θ/D c θ-S k θ*g c θ):=
    ((continuous_const.mul (T_cont k)).div (continuous_const.sub continuous_cos)
      (fun θ=>(D_pos cp θ).ne')).sub ((S_cont k).mul (g_cont cp))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π)
    (fun θ _=>S_D_first cp k θ) (C.intervalIntegrable ..)
  have Z:S k π=0:=by unfold S k;exact_mod_cast sin_nat_mul_pi (l+1)
  have E: (∫θ in (0:ℝ)..π,k*T k θ/D c θ)=k*moment c (l+1):=by
    rw [moment,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold f T k
    push_cast
    ring
  rw [Z,show S k 0=0 by simp [S],zero_div,zero_div,sub_self] at H
  have F:IntervalIntegrable (fun θ=>k*T k θ/D c θ) volume 0 π:=
    ((continuous_const.mul (T_cont k)).div (continuous_const.sub continuous_cos)
        (fun θ=>(D_pos cp θ).ne')).intervalIntegrable ..
  have G:IntervalIntegrable (fun θ=>S k θ*g c θ) volume 0 π:=
    ((S_cont k).mul (g_cont cp)).intervalIntegrable ..
  rw [intervalIntegral.integral_sub F G,E] at H
  change (∫θ in (0:ℝ)..π,S k θ*g c θ)=k*moment c (l+1)
  linarith

def projection(C c:ℝ)(l:ℕ):ℝ:=
    4*π/(l+1)*(∫θ in (0:ℝ)..π,gegenOne l (cos θ)*sin θ^2*density C c θ)

theorem actual_angular_projection {c:ℝ}(cp:1<c)(C:ℝ)(l:ℕ):
    projection C c l= C*π*((l:ℝ)*(l+2))/12*moment c (l+1):=by
  let k:ℝ:=l+1
  have Z:S k π=0:=by unfold S k;exact_mod_cast sin_nat_mul_pi (l+1)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun θ _=>W_first cp k θ)
    (((S_cont k).mul ((gDD_cont cp).add ((continuous_const.mul (g_cont cp)) : Continuous (fun θ=>k^2*g c θ)))).intervalIntegrable ..)
  have Wpi:W c k π=0:=by simp [W,Z,g,sin_pi]
  have W0:W c k 0=0:=by simp [W,S,g]
  rw [Wpi,W0] at H
  have E:(∫θ in (0:ℝ)..π,S k θ*(gDD c θ+g c θ))=(1-k^2)*
      (∫θ in (0:ℝ)..π,S k θ*g c θ):=by
    have J:(∫θ in (0:ℝ)..π,S k θ*(gDD c θ+k^2*g c θ))=
        (∫θ in (0:ℝ)..π,S k θ*(gDD c θ+g c θ))+
        (1:ℝ)*(k^2-1)*(∫θ in (0:ℝ)..π,S k θ*g c θ):=by
      simp only [one_mul]
      have F:IntervalIntegrable (fun θ=>S k θ*(gDD c θ+g c θ)) volume 0 π:=
        ((S_cont k).mul ((gDD_cont cp).add (g_cont cp))).intervalIntegrable ..
      have G:IntervalIntegrable (fun θ=>(k^2-1)*(S k θ*g c θ)) volume 0 π:=
        (Continuous.const_mul ((S_cont k).mul (g_cont cp)) _).intervalIntegrable ..
      rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add F G]
      apply intervalIntegral.integral_congr;intro θ _;ring
    rw [J,sub_self] at H
    linarith
  have K:(∫θ in (0:ℝ)..π,gegenOne l (cos θ)*sin θ^2*density C c θ)=
      -C/48*(∫θ in (0:ℝ)..π,S k θ*(gDD c θ+g c θ)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [show gegenOne l (cos θ)*sin θ^2=(gegenOne l (cos θ)*sin θ)*sin θ by ring,sine_identity]
    unfold gDD density S k
    ring
  unfold projection
  rw [K,E,angular_primitive cp l]
  dsimp [k]
  field_simp [show (l:ℝ)+1≠0 by positivity] <;>ring

theorem physical_projected_charge {r c:ℝ}(rp:0<r)(rh:r<1)(cp:1<c)(H:2*c*r=1+r^2)(C:ℝ)(l:ℕ):
    projection C c l=C*π^2*((l:ℝ)*(l+2))/6*r^(l+2)/(1-r^2):=by
  rw [actual_angular_projection cp,exact_moment rp rh cp H (l+1)]
  ring
#print axioms actual_angular_projection
#print axioms physical_projected_charge
end AdS5CFT4.Gauge.CurrentCylinder
