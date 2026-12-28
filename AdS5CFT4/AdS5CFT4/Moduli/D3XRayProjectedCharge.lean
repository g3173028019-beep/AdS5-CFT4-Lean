import AdS5CFT4.Moduli.D3XRayPhysical
noncomputable section
namespace AdS5CFT4.Moduli.Multi.XRay
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators InnerProductSpace

lemma perp_transverse_move (x w u v : D3Transverse) (hv : inner ℝ v u=0) (e:ℝ) :
    perp u (x+e • v-w)=perp u (x-w)+e • v:=by
  unfold perp
  rw [show x+e • v-w=(x-w)+e • v by abel,
    inner_add_left,real_inner_smul_left,hv,mul_zero,add_zero]
  abel

def projectedCharge {N:ℕ}(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(x u:D3Transverse):ℝ:=by
  classical
  exact ∑ a:Fin N,if perp u (x-P a)=0 then Q a else 0

theorem projected_charge_limit {N:ℕ}(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
  (x u v:D3Transverse)(hv:inner ℝ v u=0)(vn:‖v‖=1):
  Tendsto (fun e:ℝ=>e^3*projectedPotential P Q (x+e • v) u) (𝓝[>]0)
    (𝓝 ((π/2)*projectedCharge P Q x u)):=by
  classical
  have each(a:Fin N):Tendsto (fun e:ℝ=>e^3*(Q a*(π/(2*‖perp u (x+e • v-P a)‖^3))))
      (𝓝[>]0) (𝓝 ((π/2)*(if perp u (x-P a)=0 then Q a else 0))) :=by
    by_cases hz:perp u (x-P a)=0
    · rw [if_pos hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e ep
      have epos:0<e:=ep
      rw [perp_transverse_move x (P a) u v hv,hz,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos epos,vn,mul_one]
      field_simp [epos.ne'] <;>ring
    · rw [if_neg hz,mul_zero]
      let f(e:ℝ):ℝ:=e^3*(Q a*(π/(2*‖perp u (x-P a)+e • v‖^3)))
      have C:ContinuousAt f 0:=by
        unfold f
        fun_prop (disch:=simp [hz])
      have f0:f 0=0:=by simp [f]
      have H: Tendsto f (𝓝[>]0) (𝓝 0):=by
        have L: Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)):=(C.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto
        rw [f0] at L
        exact L
      apply H.congr
      intro e
      simp only [f,perp_transverse_move x (P a) u v hv]
  unfold projectedPotential projectedCharge
  simp only [mul_sum]
  exact tendsto_finsetSum _ (fun a _=>each a)

theorem projected_charge_regular {N:ℕ}(P:Fin N→D3Transverse)
  (x u v:D3Transverse)(hv:inner ℝ v u=0)(vn:‖v‖=1):
  ∀ᶠ e:ℝ in 𝓝[>]0,∀a,perp u (x+e • v-P a)≠0:=by
  have V:v≠0:=by intro h;rw [h,norm_zero] at vn;norm_num at vn
  apply Filter.eventually_all.mpr
  intro a
  by_cases hz:perp u (x-P a)=0
  · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e ep
    have epos:0<e:=ep
    rw [perp_transverse_move x (P a) u v hv,hz,zero_add]
    exact smul_ne_zero epos.ne' V
  · have C:Continuous (fun e:ℝ=>perp u (x-P a)+e • v):=by fun_prop
    have H:∀ᶠ e:ℝ in 𝓝 (0:ℝ),perp u (x-P a)+e • v≠0:=
      C.continuousAt.eventually_ne (by simpa using hz)
    filter_upwards [H.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with e he
    simpa only [perp_transverse_move x (P a) u v hv] using he

theorem actual_projected_charge_readout {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
   (x u v:D3Transverse)(un:‖u‖=1)(hv:inner ℝ v u=0)(vn:‖v‖=1):
   Tendsto (fun e:ℝ=>e^3*(∫ t:ℝ,lineExcess h P Q (x+e • v) u t)) (𝓝[>]0)
     (𝓝 ((π/2)*projectedCharge P Q x u)):=by
  apply (projected_charge_limit P Q x u v hv vn).congr'
  filter_upwards [projected_charge_regular P x u v hv vn] with e he
  rw [(actual_xray h P Q (x+e • v) u un he).2]

theorem projected_charge_positive_iff {N:ℕ}(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
   (qp:∀a,0<Q a)(x u:D3Transverse):
   0<projectedCharge P Q x u ↔ ∃a,perp u (x-P a)=0:=by
  classical
  unfold projectedCharge
  constructor
  · intro H
    by_contra! hn
    simp [hn] at H
  · rintro ⟨a,ha⟩
    exact sum_pos' (fun b _=>by split_ifs <;> first | exact (qp b).le | exact le_rfl)
      ⟨a,mem_univ _,by simpa [ha] using qp a⟩
#print axioms projected_charge_limit
#print axioms projected_charge_regular
#print axioms actual_projected_charge_readout
#print axioms projected_charge_positive_iff
end AdS5CFT4.Moduli.Multi.XRay
