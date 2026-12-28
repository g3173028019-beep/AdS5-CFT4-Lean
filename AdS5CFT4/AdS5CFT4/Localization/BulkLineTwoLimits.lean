import AdS5CFT4.Localization.BulkLineTwoDictionary
/-! Actual coordinate limits of the same connected diagram. Bulk
coincidence is punctured in full R⁴, with a nonzero transverse
radius; the defect OPE limit scales both transverse vectors to the
line while keeping the longitudinal separation nonzero. -/
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace AdS5CFT4.Localization.BulkLineTwo
open KonishiLine DefectWeak

abbrev Trans:=EuclideanSpace ℝ (Fin 3)
abbrev Bulk:=ℝ×Trans
def sepSq(x y:Bulk):ℝ:=(x.1-y.1)^2+‖x.2-y.2‖^2
def sep(x y:Bulk):ℝ:=sqrt (sepSq x y)
theorem sep_nonneg(x y:Bulk):0 ≤ sepSq x y:=by unfold sepSq;positivity
theorem sep_pos{x y:Bulk}(H:x≠y):0<sepSq x y:=by
  by_cases Z:x.1=y.1
  · have E:x.2≠y.2:=fun E↦H (Prod.ext Z E)
    unfold sepSq;rw [Z,sub_self,zero_pow (by decide),zero_add]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr E)) _
  · unfold sepSq;exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr Z)) (sq_nonneg _)
theorem sep_square(x y:Bulk):sep x y^2=sepSq x y:=sq_sqrt (sep_nonneg x y)

def geomDiagram(N:ℕ)(κ:ℝ)(u v:Y)(x y:Bulk):ℂ:=
  rawDiagram N κ u v ‖x.2‖ x.1 ‖y.2‖ y.1 (sep x y)
def geomCoeff(N:ℕ)(κ:ℝ)(u v:Y):ℂ:=
  (κ:ℂ)^3*cas N (1/N)*(π:ℂ)^2*dot u v*u 5*v 5

theorem geom_exact{N:ℕ}(H:1<N)(κ:ℝ)(u v:Y)(x y:Bulk)(X:0<‖x.2‖)(Z:0<‖y.2‖):
    geomDiagram N κ u v x y=geomCoeff N κ u v/((‖x.2‖:ℂ)*(‖y.2‖:ℂ)*(sepSq x y:ℂ)):=by
  unfold geomDiagram geomCoeff
  rw [actual_diagram H κ u v X Z]
  rw [←Complex.ofReal_pow (sep x y) 2,sep_square]

theorem bulk_limit{N:ℕ}(H:1<N)(κ:ℝ)(u v:Y)(x:Bulk)(X:0<‖x.2‖):
    Tendsto (fun y:Bulk↦(sepSq x y:ℂ)*geomDiagram N κ u v x y) (𝓝[≠]x)
      (𝓝 (rawBulkCoeff N κ u v ‖x.2‖ x.1)):=by
  have C:ContinuousAt (fun y:Bulk↦(‖y.2‖:ℂ)) x:=Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd) |>.continuousAt
  have A:ContinuousAt (fun y:Bulk↦geomCoeff N κ u v/((‖x.2‖:ℂ)*(‖y.2‖:ℂ))) x:=
    continuousAt_const.div (continuousAt_const.mul C) (mul_ne_zero (by exact_mod_cast X.ne') (by exact_mod_cast X.ne'))
  have E:geomCoeff N κ u v/((‖x.2‖:ℂ)*(‖x.2‖:ℂ))=rawBulkCoeff N κ u v ‖x.2‖ x.1:=by
    rw [bulk_channel_exact H κ u v X]
    unfold geomCoeff;ring
  have T:=A.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[≠]x≤𝓝 x)
  rw [E] at T
  apply T.congr'
  have L:∀ᶠ y:Bulk in 𝓝[≠]x,0<‖y.2‖:=((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds X).filter_mono nhdsWithin_le_nhds
  filter_upwards [L,self_mem_nhdsWithin] with y P J
  have D:0<sepSq x y:=sep_pos (Ne.symm (show y≠x by exact J))
  rw [geom_exact H κ u v x y X P]
  field_simp [show (sepSq x y:ℂ)≠0 by exact_mod_cast D.ne']

def approach(z:ℝ)(a:Trans)(e:ℝ):Bulk:=(z,e•a)
theorem approach_r(z:ℝ)(a:Trans){e:ℝ}(E:0<e):‖(approach z a e).2‖=e*‖a‖:=by
  unfold approach
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos E]
theorem original_sep(z w:ℝ)(a b:Trans){e:ℝ}(E:0<e):
    sepSq (approach z a e) (approach w b e)=(z-w)^2+e^2*‖a-b‖^2:=by
  unfold sepSq approach
  simp only [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos E,mul_pow]

theorem defect_limit{N:ℕ}(H:1<N){κ:ℝ}(K:0<κ)(u v:Y){z w:ℝ}(Z:z≠w)(a b:Trans)
    (A:0<‖a‖)(B:0<‖b‖):
    Tendsto (fun e:ℝ↦((‖(approach z a e).2‖*‖(approach w b e).2‖:ℝ):ℂ)*
      geomDiagram N κ u v (approach z a e) (approach w b e)) (𝓝[>]0)
      (𝓝 ((∑i:Fin 6,rawLetterCoeff N κ u i*rawLetterCoeff N κ v i/((κ:ℂ)*cas N (1/N)))/((z:ℂ)-(w:ℂ))^2)):=by
  have D:ContinuousAt (fun e:ℝ↦(((z-w)^2+e^2*‖a-b‖^2:ℝ):ℂ)) 0:=by fun_prop
  have C:ContinuousAt (fun e:ℝ↦geomCoeff N κ u v/(((z-w)^2+e^2*‖a-b‖^2:ℝ):ℂ)) 0:=
    continuousAt_const.div D (by push_cast;simp [sub_ne_zero.mpr (show (z:ℂ)≠(w:ℂ) by exact_mod_cast Z)])
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  have Q:(∑i:Fin 6,rawLetterCoeff N κ u i*rawLetterCoeff N κ v i/((κ:ℂ)*cas N (1/N)))=geomCoeff N κ u v:=defect_channel_exact H K u v
  rw [Q]
  simp only [zero_pow (by decide:2≠0),zero_mul,add_zero,Complex.ofReal_pow,Complex.ofReal_sub] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have R:0<‖(approach z a e).2‖:=by rw [approach_r z a E];positivity
  have S:0<‖(approach w b e).2‖:=by rw [approach_r w b E];positivity
  rw [geom_exact H κ u v _ _ R S,original_sep z w a b E]
  push_cast
  field_simp [show (‖(approach z a e).2‖:ℂ)≠0 by exact_mod_cast R.ne',
    show (‖(approach w b e).2‖:ℂ)≠0 by exact_mod_cast S.ne']

#print axioms bulk_limit
#print axioms defect_limit
end AdS5CFT4.Localization.BulkLineTwo
