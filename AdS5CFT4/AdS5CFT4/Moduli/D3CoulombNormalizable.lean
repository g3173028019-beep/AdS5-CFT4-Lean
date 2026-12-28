import AdS5CFT4.Moduli.D3CoulombKKField

/-! The actual solution evaluated in the Poincaré chart r=L²/z:
the light field is a pure zᵏ mode. This tests the radial equation on
the genuinely extracted mode, not merely on a field with the same
angular quantum numbers. At the BF bound the log source is absent. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Real Polynomial Filter Set
open AdS5CFT4.Protected.KK
open scoped Topology
def normalCoeff {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ)(L:ℝ)(e:TowerFrame):ℝ:=
  sphereProfile P Q k (e 0)/(4*k*L^4*(L^2)^k)
def geometricS {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ)(L:ℝ)(e:TowerFrame)(z:ℝ):ℝ:=
  let r:=L^2/z
  let Y:=sphereProfile P Q k
  sMode (k:ℝ) (sphereTrace (L^4/r^4) (1/(L^4*r^k)*Y (e 0)))
    (readB L e r k (modeWarp 1 k Y))

theorem normalizable {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ){k:ℕ}(hk:2≤k)
    {L:ℝ}(hL:0<L)(e:TowerFrame)(oe:(rows e).det=1){z:ℝ}(hz:0<z) :
    geometricS P Q k L e z = normalCoeff P Q k L e * z^k :=by
  have h:=(actual_light_mode hL (by positivity :0<L^2/z) e oe 1 hk
    (sphereProfile P Q k) (profile_smooth P Q k (e 0))).2.1
  change sMode _ _ _=_; rw [h,normalCoeff,div_pow]
  have pos:0<(k:ℝ):=by exact_mod_cast (by omega :0<k)
  field_simp <;>ring

theorem actual_radial_KG {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(n:ℕ)
    {L:ℝ}(hL:0<L)(e:TowerFrame)(oe:(rows e).det=1){z:ℝ}(hz:0<z):
    radialBox (geometricS P Q (n+2) L e) z=
    light (n+2)*geometricS P Q (n+2) L e z :=by
  let s:=geometricS P Q (n+2) L e
  let A:=normalCoeff P Q (n+2) L e
  let p:ℝ[X]:=C A*X^(n+2)
  have eq:s=ᶠ[𝓝 z] fun x↦p.eval x:=by
    filter_upwards [lt_mem_nhds hz] with x hx
    simpa [s,A,p] using normalizable P Q (by omega :2≤n+2) hL e oe hx
  have ode:=congrArg (eval z) (box_monomial n A)
  change radialBox s z=light (n+2)*s z
  rw [eq.eq_of_nhds]
  rw [show radialBox s z=radialBox (fun x↦p.eval x) z from by rw [radialBox,eq.deriv.deriv_eq,eq.deriv_eq];rfl,
    ←eval_box]
  simpa [p,Polynomial.smul_eq_C_mul] using ode

theorem bf_no_log {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    {L:ℝ}(hL:0<L)(e:TowerFrame)(oe:(rows e).det=1):
    Tendsto (fun z↦geometricS P Q 2 L e z/(-z^2*log z)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun z↦geometricS P Q 2 L e z/z^2) (𝓝[>] 0) (𝓝 (normalCoeff P Q 2 L e)) :=by
  let A:=normalCoeff P Q 2 L e
  have pos:∀ᶠ z:ℝ in 𝓝[>] 0,0<z:=self_mem_nhdsWithin
  have l:Tendsto (fun z:ℝ↦(-A)*(log z)⁻¹) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero).const_mul (-A)
  constructor
  · apply l.congr';filter_upwards [pos] with z hz
    rw [normalizable P Q (by decide) hL e oe hz]
    change -A*(log z)⁻¹=A*z^2/(-z^2*log z)
    rw [div_eq_mul_inv,mul_inv_rev,inv_neg];field_simp <;>ring
  · apply (tendsto_const_nhds (x:=A)).congr'
    filter_upwards [pos] with z hz;rw [normalizable P Q (by decide) hL e oe hz]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')).symm

#print axioms actual_radial_KG
#print axioms bf_no_log
end AdS5CFT4.Moduli.Multipoles.Mode
