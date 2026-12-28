import AdS5CFT4.Gauge.BulkSoundOnShell

/-! # The actual Schwarzschild-coordinate ingoing master field
Return from the compact integral variables to Z=f^(-iw/2)u²y, and verify
the original second-order differential equation at actual derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter
open scoped Topology

def regMode (c q : ℂ) (u : ℝ) := (u:ℂ)^2*normalY c q u
def regModeD (c q : ℂ) (u : ℝ) := 2*(u:ℂ)*normalY c q u+(u:ℂ)^2*extn (solveD c q) u
def metricMode (c q : ℂ) (u : ℝ) := ing (c*q) u*regMode c q u
def metricModeD (c q : ℂ) (u : ℝ) := ing (c*q) u*(regModeD c q u+ingLog (c*q) u*regMode c q u)

private theorem uD (t : ℝ) : HasDerivAt (fun s : ℝ=>(s:ℂ)) (1:ℂ) t := (hasDerivAt_id' t).ofReal_comp
private theorem fp {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : f (t:ℂ)≠0 := by
  unfold f;exact_mod_cast (show 1-t^2≠0 by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])])
theorem ingLog_deriv {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (w : ℂ) :
    HasDerivAt (fun u : ℝ=>ingLog w u) (ingLog' w t) t := by
  have x:=uD t
  apply ((x.const_mul (I*w)).div ((hasDerivAt_const t (1:ℂ)).fun_sub (x.pow 2)) (fp ht)).congr_deriv
  unfold ingLog' f;simp only [Pi.pow_apply,Pi.sub_apply];ring

theorem reg_diff (c q : ℂ) (t : ℝ) : HasDerivAt (regMode c q) (regModeD c q t) t := by
  apply (((uD t).pow 2).mul (y_der c q t)).congr_deriv;unfold regModeD;simp only [Pi.pow_apply];ring

theorem original_d (c q : ℂ) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (metricMode c q) (metricModeD c q t) t := by
  apply ((ing_deriv ht (c*q)).mul (reg_diff c q t)).congr_deriv;unfold metricModeD;ring

theorem original_equation {c q : ℂ} (ok : good c q) (ev : evans c q=0) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    master (c*q) q t (metricMode c q t) (deriv (metricMode c q) t) (deriv (deriv (metricMode c q)) t)=0 := by
  obtain ⟨d,hd,eq⟩:=on_shell ok ev ht
  have v:=uD t
  let m2:= 2*normalY c q t+4*(t:ℂ)*extn (solveD c q) t+(t:ℂ)^2*d
  have e : HasDerivAt (regModeD c q) m2 t := by
    apply (((v.const_mul 2).mul (y_der c q t)).add ((v.pow 2).mul hd)).congr_deriv
    unfold m2;simp only [Pi.pow_apply];ring
  have form := (ing_deriv ht (c*q)).mul (e.add ((ingLog_deriv ht (c*q)).mul (reg_diff c q t)))
  have M : HasDerivAt (metricModeD c q)
      (ing (c*q) t*(m2+2*ingLog (c*q) t*regModeD c q t+
        (ingLog' (c*q) t+(ingLog (c*q) t)^2)*regMode c q t)) t := by
    apply form.congr_deriv;simp only [Pi.add_apply,Pi.mul_apply];ring
  have loc : deriv (metricMode c q) =ᶠ[𝓝 t] metricModeD c q := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs;exact (original_d c q hs).deriv
  rw [(M.congr_of_eventuallyEq loc).deriv,(original_d c q ht).deriv]
  unfold metricMode metricModeD
  rw [remove_ingoing (fp ht) (by exact_mod_cast (show 1+t≠0 by linarith [ht.1]))]
  change _*regular c q t _ _ m2=0;rw [show regular c q t (regMode c q t) (regModeD c q t) m2=0 from eq,mul_zero]

theorem physical_endpoints (c q : ℂ) :
    metricMode c q 0=0 ∧ regMode c q 1=1 ∧
    Tendsto (fun u : ℝ=>metricMode c q u/(u:ℂ)^2) (𝓝[>] 0)
      (𝓝 (profile c q VectorShear.zero)) := by
  refine ⟨by simp [metricMode,regMode],by simp [regMode,normalY],?_⟩
  have ic : ContinuousAt (ing (c*q)) 0 := by
    unfold ing;fun_prop (disch:=norm_num)
  have cc:=(ic.mul (y_der c q 0).continuousAt).continuousWithinAt (s:=Ioi 0)
  have z:ing (c*q) 0=1 := by simp [ing]
  rw [show profile c q VectorShear.zero=normalY c q 0 from (y_eq c q VectorShear.zero).symm]
  apply Tendsto.congr' _ (show Tendsto (fun t=>ing (c*q) t*normalY c q t) (𝓝[>] 0) _ by have e:=cc.tendsto;change Tendsto (fun t=>ing (c*q) t*normalY c q t) _ (𝓝 (ing (c*q) 0*normalY c q 0)) at e;simpa [z] using e)
  filter_upwards [self_mem_nhdsWithin] with t ht;change 0<t at ht
  unfold metricMode regMode;field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

#print axioms original_equation
#print axioms physical_endpoints
end AdS5CFT4.Gauge.BulkSound
