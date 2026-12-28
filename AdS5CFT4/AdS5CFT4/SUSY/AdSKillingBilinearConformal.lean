import AdS5CFT4.SUSY.AdSKillingBilinearSlash
/-! Exact conformal-conformal polarized KSE bilinear equals a linear
combination of the separately checked genuine special conformal
Killing fields, with the radial z and quadratic z² terms intact. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
lemma eta_cast_square(j:Fin 5):(η j:ℂ)*(η j:ℂ)=1:=by exact_mod_cast eta_square j
lemma special_sum_read {L:ℝ}(hL:0<L)(a c:V4)(x:Boundary)(z:ℝ)(j:Fin 5):
 (∑i:Fin 4,seedPcoef L a c i*(special i (point x z) j:ℂ))=
 (2*(point x z j:ℂ)/(L:ℂ))*traceX x a c-
  (qSquare (point x z):ℂ)*∑i:Fin 4,seedPcoef L a c i*(de j i.castSucc:ℂ):=by
 have E(i:Fin 4):seedPcoef L a c i*(special i (point x z) j:ℂ)=
   (2*(point x z j:ℂ)/(L:ℂ))*((x i:ℂ)*aCurrent a c i.castSucc)-
   (qSquare (point x z):ℂ)*(seedPcoef L a c i*(de j i.castSucc:ℂ)):=by
  unfold special seedPcoef
  rw [point_x]
  push_cast
  have U:((η i.castSucc:ℂ)^2)=1:=by rw [pow_two,eta_cast_square]
  field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
  linear_combination 2*(x i:ℂ)*(point x z j:ℂ)*aCurrent a c i.castSucc*U
 simp_rw [E,Finset.sum_sub_distrib,←Finset.mul_sum,traceX]
lemma special_sum_radial {L:ℝ}(hL:0<L)(a c:V4)(x:Boundary)(z:ℝ):
 (∑i:Fin 4,seedPcoef L a c i*(special i (point x z) rid:ℂ))=
  (2*(z:ℂ)/(L:ℂ))*traceX x a c:=by
 rw [special_sum_read hL,point_rad]
 simp [de,Ne.symm (boundary_ne _)]
lemma special_sum_boundary {L:ℝ}(hL:0<L)(a c:V4)(x:Boundary)(z:ℝ)(j:Fin 4):
 (∑i:Fin 4,seedPcoef L a c i*(special i (point x z) j.castSucc:ℂ))=
  (2*(x j:ℂ)/(L:ℂ))*traceX x a c-(qSquare (point x z):ℂ)*seedPcoef L a c j:=by
 rw [special_sum_read hL,point_x]
 have H:(∑i:Fin 4,seedPcoef L a c i*(de j.castSucc i.castSucc:ℂ))=seedPcoef L a c j:=by
  rw [show (∑i:Fin 4,seedPcoef L a c i*(de j.castSucc i.castSucc:ℂ))=
    ∑i:Fin 4,if j=i then seedPcoef L a c i else 0 by
     apply Finset.sum_congr rfl;intro i hi
     by_cases H:j=i <;>simp [de,H]]
  simp
 rw [H]
theorem conformal_bilinear {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(a c:V4)
 (ha:rGamma *ᵥ a=a)(hc:rGamma *ᵥ c=c)(j:Fin 5):
 coordBilinear L a 0 c 0 x z j= -(∑i:Fin 4,seedPcoef L a c i*(special i (point x z) j:ℂ)):=by
 refine Fin.lastCases ?_ (fun i=>?_) j
 · rw [show Fin.last 4=rid from rfl,coordBilinear,raw_K_radial _ _ _ hz ha hc,
       special_sum_radial hL,eta_radial]
   push_cast
   ring
 · rw [coordBilinear,raw_K_boundary _ _ _ hz _ ha hc,special_sum_boundary hL,qSquare_split]
   unfold seedPcoef xNorm
   push_cast
   have U:((η i.castSucc:ℂ)^2)=1:=by rw [pow_two,eta_cast_square]
   field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',
               show (z:ℂ)≠0 by exact_mod_cast hz.ne']
   linear_combination -2*(x i:ℂ)*traceX x a c*U
#print axioms special_sum_read
#print axioms conformal_bilinear
end AdS5CFT4.SUSY.IIBSpin.Kosmann
