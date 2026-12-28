import AdS5CFT4.Localization.IndexHaarRealFugacity
import AdS5CFT4.Localization.IndexBulkFock

/-! Bind the actual full confined real angular integral to the
independently measured short KK plus singleton plethystic product.
The exact singleton factorization retains the true p q = Y0 Y1 Y2
balance. Generic complex fugacity continuation is not asserted. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Filter Complex
open scoped Topology
noncomputable section

def complexY(Y:Fin 3→ℝ):Fin 3→ℂ:=fun i=>Y i

theorem realLetter_matches {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(Bal:Y 0*Y 1*Y 2=p*q)(n:ℕ):
    (realLetter p q Y n:ℂ)=AdS5CFT4.SUSY.OneLetter.f ((p:ℂ)^(n+1)) ((q:ℂ)^(n+1))
      (KKIndex.windY (complexY Y) n):=by
  have PN:‖(p:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos P.1] using P.2
  have QN:‖(q:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos Q.1] using Q.2
  have B:KKIndex.e3 (complexY Y)=(p:ℂ)*(q:ℂ):=by
    unfold KKIndex.e3 complexY;exact_mod_cast Bal
  have F:=KKIndex.factor_at_winding PN QN B n
  unfold realLetter
  push_cast
  unfold complexY at F ⊢
  rw [←F]
  ring

theorem confinedFactor_cast {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(Bal:Y 0*Y 1*Y 2=p*q)(n:ℕ):
    (((1-realLetter p q Y n)⁻¹:ℝ):ℂ)=KKIndex.confinedFactor p q (complexY Y) n:=by
  push_cast
  unfold KKIndex.confinedFactor
  rw [realLetter_matches P Q Bal n]

theorem real_euler_bulk_product {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(Bal:Y 0*Y 1*Y 2=p*q):
    (eulerProduct (realLetter p q Y):ℂ)=
      Complex.exp (∑'n:ℕ,KKIndex.fockTerm p q (complexY Y) n):=by
  have PN:‖(p:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos P.1] using P.2
  have QN:‖(q:ℂ)‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos Q.1] using Q.2
  have YN(i:Fin 3):‖complexY Y i‖<1:=by simpa [complexY,Real.norm_eq_abs,abs_of_pos (H i).1] using (H i).2
  have B:KKIndex.e3 (complexY Y)=(p:ℂ)*(q:ℂ):=by
    unfold KKIndex.e3 complexY;exact_mod_cast Bal
  obtain ⟨S,SE⟩:=KKIndex.actual_confined_product PN QN YN B
  have T:=S.hasProd.tendsto_prod_nat
  rw [SE] at T
  let c:=realLetter p q Y
  have HC:Summable (fun i=>|c i|):=letter_summable P Q H P0 Q1
  have QC(i:ℕ):|c i|<1:=by
    have L:=letter_nonneg_lt P Q H P0 Q1 i
    change |realLetter p q Y i|<1
    rw [abs_of_nonneg L.1];exact L.2
  obtain ⟨a,A,AA⟩:=strict_chamber_uniform c HC QC
  have TL:=continuous_ofReal.continuousAt.tendsto.comp (euler_limit c HC AA A)
  apply tendsto_nhds_unique (TL.congr (fun K=>?_)) T
  change (((∏i:Fin K,(1-c i)⁻¹):ℝ):ℂ)=∏n∈range K,KKIndex.confinedFactor p q (complexY Y) n
  rw [Complex.ofReal_prod,Fin.prod_univ_eq_prod_range (fun i:ℕ=>(((1-c i)⁻¹:ℝ):ℂ)) K]
  apply prod_congr rfl;intro n _
  exact confinedFactor_cast P Q Bal n

theorem full_real_gauge_bulk_limit {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(Bal:Y 0*Y 1*Y 2=p*q):
    Tendsto (fun N:ℕ=>(fullIndex N (realLetter p q Y):ℂ)) atTop
      (𝓝 (Complex.exp (∑'n:ℕ,KKIndex.fockTerm p q (complexY Y) n))):=by
  rw [←real_euler_bulk_product P Q H P0 Q1 Bal]
  exact continuous_ofReal.continuousAt.tendsto.comp (real_letter_actual_limit P Q H P0 Q1)

#print axioms realLetter_matches
#print axioms full_real_gauge_bulk_limit
end
end AdS5CFT4.Localization.IndexHaarStable
