import AdS5CFT4.Localization.IndexHaarCenterTorusIntegrand
/-! Final genuine determinant-one finite-rank angle readout versus
the independent bulk short-particle PE, after exact singlet removal.
The usual SU(N) Weyl integration and supersymmetric localization
identifications are the named physical inputs. -/
namespace AdS5CFT4.Localization.IndexHaarStable.CenterTorus
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem determinant_one_KK_limit {p q:ℝ}{Y:Fin 3→ℝ}
    (P:0<p∧p<1)(Q:0<q∧q<1)(H:∀i,0<Y i∧Y i<1)
    (P0:p ≤ Y 0)(Q1:q ≤ Y 1)(Bal:Y 0*Y 1*Y 2=p*q)
    (R:∀n,KKIndex.denom (KKIndex.windY (complexY Y) n)≠0):
    Tendsto (fun n:ℕ=>((∫s:Torus n,tintegrand (realLetter p q Y) (special s):ℝ):ℂ)) atTop
      (𝓝 (Complex.exp (∑'i,gravTerm p q (complexY Y) i))):=by
  simp only [←determinant_one_angular_integral]
  exact (tendsto_add_atTop_iff_nat 1).2 (real_KK_no_singleton_limit P Q H P0 Q1 Bal R)

#print axioms determinant_one_KK_limit
end
end AdS5CFT4.Localization.IndexHaarStable.CenterTorus
