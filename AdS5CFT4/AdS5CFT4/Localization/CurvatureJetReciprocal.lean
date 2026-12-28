import AdS5CFT4.Localization.CurvatureWeakJetLimit
/-! Exact quotient of continuous second-order jets with a
genuine nonvanishing denominator. This is needed for the
full Bessel normalization I1(φ), not a formal reciprocal. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureWeakJet

lemma expansion_joint_cont{r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (E:Expansion r f a b c):ContinuousOn (fun q:T=>f q.1 q.2) (domain r):=by
  have F:ContinuousOn (fun q:T=>a q.2+(q.1:ℂ)*b q.2+(q.1:ℂ)^2*(c q.2+E.rem q.1 q.2)) (domain r):=by
    have A:ContinuousOn (fun q:T=>a q.2) (domain r):=(E.a_cont.comp continuous_snd).continuousOn
    have B:ContinuousOn (fun q:T=>b q.2) (domain r):=(E.b_cont.comp continuous_snd).continuousOn
    have C:ContinuousOn (fun q:T=>c q.2) (domain r):=(E.c_cont.comp continuous_snd).continuousOn
    have G:ContinuousOn (fun q:T=>(q.1:ℂ)) (domain r):=(Complex.continuous_ofReal.comp continuous_fst).continuousOn
    exact (A.add (G.mul B)).add ((G.pow 2).mul (C.add E.rem_cont))
  apply F.congr
  intro q Q
  exact E.identity q.1 Q.1 q.2

lemma expansion_slice_value_cont{r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (E:Expansion r f a b c)(g:ℝ)(G:g∈Icc (-r) r):Continuous (f g):=by
  have A:Continuous (fun p:Point=>a p+(g:ℂ)*b p+(g:ℂ)^2*(c p+E.rem g p)):=
    (E.a_cont.add (E.b_cont.const_mul _)).add ((E.c_cont.add (slice_cont E g G)).const_mul _)
  have H:f g=fun p=>a p+(g:ℂ)*b p+(g:ℂ)^2*(c p+E.rem g p):=funext (E.identity g G)
  rw [H];exact A

def pullExpansion{r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (E:Expansion r f a b c)(P:Point→Point)(C:Continuous P):
    Expansion r (fun g p=>f g (P p)) (a∘P) (b∘P) (c∘P) where
  rem:=fun g p=>E.rem g (P p)
  identity:=fun g G p=>E.identity g G (P p)
  a_cont:=E.a_cont.comp C
  b_cont:=E.b_cont.comp C
  c_cont:=E.c_cont.comp C
  rem_cont:=E.rem_cont.comp
    (continuous_fst.prodMk (C.comp continuous_snd)).continuousOn
    (fun _ Q=>⟨Q.1,mem_univ _⟩)
  rem_zero:=fun p=>E.rem_zero (P p)

def inverseExpansion{r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (E:Expansion r f a b c)(R:0≤r)(A:∀p,a p≠0)(F:∀g∈Icc (-r) r,∀p,f g p≠0):
    Expansion r (fun g p=>(f g p)⁻¹) (fun p=>(a p)⁻¹)
      (fun p=>-b p/(a p)^2) (fun p=>(b p)^2/(a p)^3-c p/(a p)^2) where
  rem:=fun g p=>-E.rem g p/(a p)^2+
    (b p+(g:ℂ)*(c p+E.rem g p))^2/((a p)^2*f g p)-(b p)^2/(a p)^3
  identity:=by
    intro g G p
    field_simp [A p,F g G p]
    rw [E.identity g G p]
    ring
  a_cont:=E.a_cont.inv₀ A
  b_cont:=E.b_cont.neg.div₀ (E.a_cont.pow 2) (fun p=>pow_ne_zero _ (A p))
  c_cont:=((E.b_cont.pow 2).div₀ (E.a_cont.pow 3) (fun p=>pow_ne_zero _ (A p))).sub
    (E.c_cont.div₀ (E.a_cont.pow 2) (fun p=>pow_ne_zero _ (A p)))
  rem_cont:=by
    have Ac:ContinuousOn (fun q:T=>a q.2) (domain r):=(E.a_cont.comp continuous_snd).continuousOn
    have Bc:ContinuousOn (fun q:T=>b q.2) (domain r):=(E.b_cont.comp continuous_snd).continuousOn
    have Cc:ContinuousOn (fun q:T=>c q.2) (domain r):=(E.c_cont.comp continuous_snd).continuousOn
    have Gc:ContinuousOn (fun q:T=>(q.1:ℂ)) (domain r):=(Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have Fc:=expansion_joint_cont E
    exact ((E.rem_cont.neg.div₀ (Ac.pow 2) (fun q _=>pow_ne_zero _ (A q.2))).add
      (((Bc.add (Gc.mul (Cc.add E.rem_cont))).pow 2).div₀ ((Ac.pow 2).mul Fc)
        (fun q Q=>mul_ne_zero (pow_ne_zero _ (A q.2)) (F q.1 Q.1 q.2)))).sub
      ((Bc.pow 2).div₀ (Ac.pow 3) (fun q _=>pow_ne_zero _ (A q.2)))
  rem_zero:=by
    intro p
    have H:=E.identity 0 ⟨by linarith,R⟩ p
    simp only [Complex.ofReal_zero,zero_mul,zero_pow (by decide:2≠0),add_zero] at H
    rw [E.rem_zero,H]
    simp
    field_simp [A p]
    ring

#print axioms expansion_joint_cont
#print axioms inverseExpansion
end AdS5CFT4.Localization.CurvatureWeakJet
