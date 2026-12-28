import AdS5CFT4.Localization.DefectBootstrapThresholdTwo
import AdS5CFT4.Localization.DefectBootstrapLightestOPE
import AdS5CFT4.Localization.DefectBPSWeakData
/-! The first nonprotected squared OPE coefficient at weak coupling is
squeezed between actual integrated constraints, rather than requiring
termwise interchange at the moving unitarity threshold. Inputs from QSC:
(Δ₀−1)/g²→4 and a uniform strictly larger next weighted dimension gap.
The independent published C(g)/g⁴→4 input is explicit. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.DefectBPS
open DefectBootstrap

lemma g2_zero:Tendsto (fun g:ℝ=>g^2) W0 (𝓝 0):=by
  simpa using ((continuous_id.continuousAt (x:=(0:ℝ))).tendsto.pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

lemma Δ_within_one(δ:ℝ→ℝ)(D:Tendsto (fun g=>(δ g-1)/g^2) W0 (𝓝 4))
    (P:∀ᶠ g in W0,1<δ g):Tendsto δ W0 (𝓝[>] 1):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,P⟩
  have T: Tendsto (fun g=>((δ g-1)/g^2)*g^2+1) W0 (𝓝 1):=by
    simpa only [mul_zero,zero_add] using (D.mul g2_zero).add_const 1
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  have X:0<g:=G
  field_simp [X.ne']
  <;>ring

def scaledDen(δ:ℝ→ℝ)(k:ℝ)(g:ℝ):ℝ:=g^4*(-I1 (δ g)-k*I2 (δ g))

lemma den_limit(δ:ℝ→ℝ)(D:Tendsto (fun g=>(δ g-1)/g^2) W0 (𝓝 4))
    (P:∀ᶠ g in W0,1<δ g)(k:ℝ):
    Tendsto (scaledDen δ k) W0 (𝓝 (1/16:ℝ)):=by
  have T:=Δ_within_one δ D P
  have F:=actual_threshold.comp T
  have S:=actual_second_scaled_threshold.comp T
  have K: Tendsto (fun g=>
       ((δ g-1)^2*(-I1 (δ g))-k*((δ g-1)^2*I2 (δ g)))/(((δ g-1)/g^2)^2))
       W0 (𝓝 (1/16:ℝ)):=by
    have E:=(F.sub (S.const_mul k)).div (D.pow 2) (by norm_num)
    norm_num at E
    change Tendsto ((fun g=> ((δ g-1)^2*(-I1 (δ g))-k*((δ g-1)^2*I2 (δ g)))) / (fun g=>((δ g-1)/g^2)^2)) W0 (𝓝 (1/16:ℝ))
    simpa only [mul_neg,Pi.div_apply] using E
  apply K.congr'
  filter_upwards [P,self_mem_nhdsWithin] with g P G
  have X:0<g:=G
  unfold scaledDen
  field_simp [X.ne',show δ g-1≠0 by linarith]
  <;>ring

def scaledNum(C:ℝ→ℝ)(k g:ℝ):ℝ:=g^2*(rhs1 (Bexact g) (C g) (Fexact g)+
    k*rhs2 (Bexact g) (C g) (Fexact g))

lemma num_limit(C:ℝ→ℝ)(A:Tendsto (c C) W0 (𝓝 4))(k:ℝ):
    Tendsto (scaledNum C k) W0 (𝓝 (1/8:ℝ)):=by
  have T:= (RHS1_weak C A).add (g2_zero.mul ((RHS2_weak C A).const_mul k))
  simp only [zero_mul,add_zero] at T
  apply T.congr
  intro g
  unfold scaledNum
  ring

def readBound(δ C:ℝ→ℝ)(k g:ℝ):ℝ:=scaledNum C k g/scaledDen δ k g

theorem read_bound_limit(δ C:ℝ→ℝ)(D:Tendsto (fun g=>(δ g-1)/g^2) W0 (𝓝 4))
    (P:∀ᶠ g in W0,1<δ g)(A:Tendsto (c C) W0 (𝓝 4))(k:ℝ):
    Tendsto (readBound δ C k) W0 (𝓝 2):=by
  change Tendsto (scaledNum C k / scaledDen δ k) W0 (𝓝 2)
  simpa only [show (1/8:ℝ)/(1/16)=2 by norm_num] using
    (num_limit C A k).div (den_limit δ D P k) (by norm_num)

lemma read_eq(δ C:ℝ→ℝ)(k:ℝ){g:ℝ}(G:0<g):
    readBound δ C k g=
    ((rhs1 (Bexact g) (C g) (Fexact g)+k*rhs2 (Bexact g) (C g) (Fexact g))/
      (-I1 (δ g)-k*I2 (δ g)))/g^2:=by
  unfold readBound scaledNum scaledDen
  have Q:g^2≠0:=pow_ne_zero _ G.ne'
  rw [show g^4=g^2*g^2 by ring,mul_assoc]
  rw [mul_div_mul_left _ _ Q,div_mul_eq_div_div_swap]

theorem actual_weak_lightest(δ a:ℝ→ℕ→ℝ)(C:ℝ→ℝ)
    (D:Tendsto (fun g=>(δ g 0-1)/g^2) W0 (𝓝 4))
    (A:Tendsto (c C) W0 (𝓝 4)){d:ℝ}(d0:1<d)
    (H:∀ᶠ g in W0,
      (∀i,1<δ g i) ∧ (∀i,0≤a g i) ∧ δ g 0<d ∧
      (∀i,0<a g (i+1)→d ≤ δ g (i+1)) ∧
      Summable (fun i=>a g i*(-I1 (δ g i))) ∧
      Summable (fun i=>a g i*I2 (δ g i)) ∧
      rhs1 (Bexact g) (C g) (Fexact g)=spectral1 (δ g) (a g) ∧
      rhs2 (Bexact g) (C g) (Fexact g)= -spectral2 (δ g) (a g)):
    Tendsto (fun g=>a g 0/g^2) W0 (𝓝 2):=by
  let δ0:ℝ→ℝ:=fun g=>δ g 0
  have P:∀ᶠ g in W0,1<δ0 g:=H.mono (fun g Q=>Q.1 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (read_bound_limit δ0 C D P A (blockRatio d)) (read_bound_limit δ0 C D P A 3)
  · filter_upwards [H,self_mem_nhdsWithin] with g H G
    have X:0<g:=G
    rcases H with ⟨D0,A0,G0,G1,S1,S2,R1,R2⟩
    have T:=(physical_lightest_interval (δ g) (a g) D0 A0 S1 S2 G0 G1 R1 R2).1
    rw [read_eq δ0 C (blockRatio d) X]
    have E:I2 (δ g 0)*(blockRatio (δ g 0)-blockRatio d)= -I1 (δ g 0)-blockRatio d*I2 (δ g 0):=by
      rw [mul_sub,←ratio_read (D0 0)]
      ring
    rw [E] at T
    exact div_le_div_of_nonneg_right T (sq_nonneg g)
  · filter_upwards [H,self_mem_nhdsWithin] with g H G
    have X:0<g:=G
    rcases H with ⟨D0,A0,G0,G1,S1,S2,R1,R2⟩
    have T:=(physical_lightest_interval (δ g) (a g) D0 A0 S1 S2 G0 G1 R1 R2).2
    rw [read_eq δ0 C 3 X]
    have E:I2 (δ g 0)*(blockRatio (δ g 0)-3)= -I1 (δ g 0)-3*I2 (δ g 0):=by
      rw [mul_sub,←ratio_read (D0 0)]
      ring
    rw [E] at T
    exact div_le_div_of_nonneg_right T (sq_nonneg g)

#print axioms actual_weak_lightest
end AdS5CFT4.Localization.DefectBPS
