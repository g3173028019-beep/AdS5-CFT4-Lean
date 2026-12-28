import AdS5CFT4.Perturbative.OdderonGaugeHomotopyJet
/-! # Every smooth closed external two-form is gauge on this open patch
For the zero first-order mass root of the IIB external two-form, dB=0.
Prove the actual smooth local Poincaré lemma by the radial homotopy,
not just the constant tensor example. This says nothing about which
gauge parameters are allowed at the conformal boundary, about global
normalizable modes, or about the Reggeized j≠1 string trajectory. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Odderon.Gauge
open Real Complex MeasureTheory Set Filter ContinuousLinearMap Finset
open scoped Topology BigOperators

def Closed(B:TwoForm):Prop:=∀x∈upper,∀i j k,
  pd (B k j) x i-pd (B k i) x j=pd (B i j) x k
def Alternating(B:TwoForm):Prop:=∀x∈upper,∀i j,B j i x= -B i j x
def termJet(B:TwoForm)(b x:Chart)(k j i:Fin 5)(t:ℝ):ℂ:=
    (t:ℂ)*((if k=i then B k j (path b x t) else 0)+
       ((x k-b k:ℝ):ℂ)*(t:ℂ)*pd (B k j) (path b x t) i)

theorem jet_cont {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(k i l:Fin 5):
    ContinuousOn (termJet B b x k i l) (Icc (0:ℝ) 1):=by
  have H:=integrand_smooth C HB k i
  have K:ContinuousOn (fun p:Chart×ℝ=>fderiv ℝ (fun y=>integrand B b k i y p.2) p.1) tube:=
    (H.fderiv_left (f:=integrand B b k i) upper_open (n:=0)).continuousOn
  have V:ContinuousOn (fun t:ℝ=>fderiv ℝ (fun y=>integrand B b k i y t) x) (Icc (0:ℝ) 1):=
    K.comp (continuous_const.prodMk continuous_id).continuousOn (fun t T=>⟨HX,T⟩)
  apply (V.clm_apply continuousOn_const).congr
  intro t T
  exact (pd_integrand C HB HX k i l T).symm

theorem primitive_pd {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(i l:Fin 5):
    pd (primitive B b i) x l=∫t in (0:ℝ)..1,∑k,termJet B b x k i l t:=by
  unfold pd primitive
  rw [fderiv_fun_sum (fun k _=>(term_diff C HB HX k i).differentiableAt)]
  rw [ContinuousLinearMap.sum_apply]
  change (∑k,pd (term B b k i) x l)=_
  simp_rw [term_pd C HB HX]
  rw [intervalIntegral.integral_finsetSum (fun k _=>
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (jet_cont C HB HX k i l))]
  rfl

theorem actual_chart_expansion(v:Chart):v=∑k:Fin 5,v k•axis k:=by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ N;simp [Ne.symm N]
  · simp

theorem pd_direction (f:Chart→ℂ) (y v:Chart):
    fderiv ℝ f y v=∑k:Fin 5,(v k:ℂ)*pd f y k:=by
  conv_lhs=>rw [actual_chart_expansion v]
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simp [pd,Algebra.smul_def]

theorem weighted_path_deriv {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(i j:Fin 5)
    {t:ℝ}(T:t∈Icc (0:ℝ) 1):
    HasDerivAt (fun s:ℝ=>(s:ℂ)^2*B i j (path b x s))
      (2*(t:ℂ)*B i j (path b x t)+(t:ℂ)^2*
        ∑k,((x k-b k:ℝ):ℂ)*pd (B i j) (path b x t) k) t:=by
  have V:ContDiffAt ℝ 1 (B i j) (path b x t):=
    (C i j).contDiffAt (upper_open.mem_nhds (path_in HB HX T))
  have P:HasDerivAt (fun s:ℝ=>path b x s) (x-b) t:=by
    simpa [path] using ((hasDerivAt_id t).smul_const (x-b)).const_add b
  have H:HasDerivAt (fun s:ℝ=>B i j (path b x s))
      (fderiv ℝ (B i j) (path b x t) (x-b)) t:=
    (V.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t P
  have Q:HasDerivAt (fun s:ℝ=>(s:ℂ)) (1:ℂ) t:=by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  rw [pd_direction] at H
  convert (Q.pow 2).mul H using 1 <;>simp <;>ring

theorem jet_difference {B:TwoForm}(D:Closed B)(A:Alternating B)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(i j:Fin 5)
    {t:ℝ}(T:t∈Icc (0:ℝ) 1):
    (∑k,termJet B b x k j i t)-(∑k,termJet B b x k i j t)=
    2*(t:ℂ)*B i j (path b x t)+(t:ℂ)^2*
        ∑k,((x k-b k:ℝ):ℂ)*pd (B i j) (path b x t) k:=by
  let y:=path b x t
  have Y:y∈upper:=path_in HB HX T
  rw [←sum_sub_distrib]
  have E(k:Fin 5):
      termJet B b x k j i t-termJet B b x k i j t=
      (t:ℂ)*(if k=i then B k j y else 0)-
      (t:ℂ)*(if k=j then B k i y else 0)+
       (t:ℂ)^2*((x k-b k:ℝ):ℂ)*pd (B i j) y k:=by
    unfold termJet
    change _=_
    have K:=D y Y i j k
    change pd (B k j) y i-pd (B k i) y j=pd (B i j) y k at K
    change (t:ℂ)*((if k=i then B k j y else 0)+((x k-b k:ℝ):ℂ)*(t:ℂ)*pd (B k j) y i)-
      (t:ℂ)*((if k=j then B k i y else 0)+((x k-b k:ℝ):ℂ)*(t:ℂ)*pd (B k i) y j)=_
    linear_combination (t:ℂ)^2*((x k-b k:ℝ):ℂ)*K
  simp_rw [E]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum]
  -- separate the two Kronecker contractions without making any field constant
  have F(k:Fin 5):(t:ℂ)^2*((x k-b k:ℝ):ℂ)*pd (B i j) y k=
      (t:ℂ)^2*(((x k-b k:ℝ):ℂ)*pd (B i j) y k):=by ring
  simp_rw [F,←mul_sum]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [A y Y i j]
  change _=_
  ring

theorem smooth_closed_exact {B:TwoForm}(C:∀i j,ContDiffOn ℝ 1 (B i j) upper)
    (D:Closed B)(A:Alternating B)
    {b x:Chart}(HB:b∈upper)(HX:x∈upper)(i j:Fin 5):
    pd (primitive B b j) x i-pd (primitive B b i) x j=B i j x:=by
  rw [primitive_pd C HB HX,primitive_pd C HB HX]
  have V(k:Fin 5):ContinuousOn (termJet B b x k j i) (Icc (0:ℝ) 1):=jet_cont C HB HX k j i
  have W(k:Fin 5):ContinuousOn (termJet B b x k i j) (Icc (0:ℝ) 1):=jet_cont C HB HX k i j
  have F:ContinuousOn (fun t:ℝ=>∑k,termJet B b x k j i t) (Icc (0:ℝ) 1):=
    continuousOn_finsetSum _ (fun k _=>V k)
  have G:ContinuousOn (fun t:ℝ=>∑k,termJet B b x k i j t) (Icc (0:ℝ) 1):=
    continuousOn_finsetSum _ (fun k _=>W k)
  have H:=(ContinuousOn.intervalIntegrable_of_Icc zero_le_one (F.sub G))
  rw [←intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc zero_le_one F)
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one G),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s:ℝ=>(s:ℂ)^2*B i j (path b x s))
      (fun t T=>by
        rw [Set.uIcc_of_le zero_le_one] at T
        rw [jet_difference D A HB HX i j T]
        exact weighted_path_deriv C HB HX i j T) H]
  simp [path]

end AdS5CFT4.Perturbative.Odderon.Gauge
#print axioms AdS5CFT4.Perturbative.Odderon.Gauge.smooth_closed_exact
