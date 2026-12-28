import AdS5CFT4.SUSY.AdSKillingBilinearMixed
/-! Exact coordinate mixed P/S polarized KSE bilinear. The ordinary
AdS bosonic field is the genuine dilatation and Lorentz vector, with
coefficients measured by Dirac pairing and actual Lorentz spin lifts. -/
noncomputable section
open Matrix BigOperators Real Finset
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
def traceLorentz(a d:V4)(x:Boundary)(k:Fin 4):ℂ:=∑i:Fin 4,(x i:ℂ)*lorentzPair a d i k
lemma lorentz_sum_radial(L:ℝ)(a d:V4)(x:Boundary)(z:ℝ):
 (∑i:Fin 4,∑j:Fin 4,mixedL L a d i j*(lorentz i j (point x z) rid:ℂ))=0:=by
 simp [lorentz_rad]
lemma lorentz_sum_boundary {L:ℝ}(hL:0<L)(a d:V4)(x:Boundary)(z:ℝ)(k:Fin 4):
 (∑i:Fin 4,∑j:Fin 4,mixedL L a d i j*(lorentz i j (point x z) k.castSucc:ℂ))=
  -(2*(η k.castSucc:ℂ)/(L:ℂ))*traceLorentz a d x k:=by
 unfold lorentz
 simp only [point_x]
 push_cast
 simp_rw [show ∀j:Fin 4,(de k.castSucc j.castSucc:ℂ)=if k=j then 1 else 0 by
  intro j;by_cases H:k=j <;>simp [de,H],mul_sub,Finset.sum_sub_distrib]
 have A:(∑i:Fin 4,∑j:Fin 4,mixedL L a d i j*
      ((η i.castSucc:ℂ)*(x i:ℂ)*(if k=j then 1 else 0)))=
    ∑i:Fin 4,mixedL L a d i k*((η i.castSucc:ℂ)*(x i:ℂ)):=by
  apply sum_congr rfl;intro i hi
  simp [mul_ite]
 have B:(∑i:Fin 4,∑j:Fin 4,mixedL L a d i j*
      ((η j.castSucc:ℂ)*(x j:ℂ)*(if k=i then 1 else 0)))=
    ∑j:Fin 4,mixedL L a d k j*((η j.castSucc:ℂ)*(x j:ℂ)):=by
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro j hj
  simp [mul_ite]
 rw [A,B]
 have C:(∑j:Fin 4,mixedL L a d k j*((η j.castSucc:ℂ)*(x j:ℂ)))=
       -(∑i:Fin 4,mixedL L a d i k*((η i.castSucc:ℂ)*(x i:ℂ))):=by
  rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl;intro i hi
  rw [mixedL_anti L a d k i,neg_mul]
 rw [C,sub_neg_eq_add,←Finset.sum_add_distrib]
 unfold traceLorentz
 rw [Finset.mul_sum]
 apply sum_congr rfl;intro i hi
 unfold mixedL
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 have U:((η i.castSucc:ℂ)^2)=1:=by rw [pow_two,eta_cast_square]
 linear_combination -2*(η k.castSucc:ℂ)*(x i:ℂ)*lorentzPair a d i k*U
theorem mixed_bilinear {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(a d:V4)
 (ha:rGamma *ᵥ a=a)(hd:rGamma *ᵥ d= -d)(j:Fin 5):
 coordBilinear L a 0 0 d x z j=
  mixedD L a d*(dilatation x z j:ℂ)+
  ∑i:Fin 4,∑k:Fin 4,mixedL L a d i k*(lorentz i k (point x z) j:ℂ):=by
 refine Fin.lastCases ?_ (fun i=>?_) j
 · rw [show Fin.last 4=rid from rfl,coordBilinear,raw_mixed_radial _ _ _ hz ha hd,
       eta_radial,dilatation_rad,lorentz_sum_radial]
   unfold mixedD
   push_cast
   ring
 · rw [coordBilinear,raw_mixed_boundary _ _ _ hz _ ha hd,mixed_slash_read,
       lorentz_sum_boundary hL]
   unfold mixedD traceLorentz
   rw [show dilatation x z i.castSucc=x i from point_x x z i]
   push_cast
   have U:((η i.castSucc:ℂ)^2)=1:=by rw [pow_two,eta_cast_square]
   field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne',show (z:ℂ)≠0 by exact_mod_cast hz.ne']
   linear_combination -(x i:ℂ)*scalarPair a d*U
#print axioms lorentz_sum_boundary
#print axioms mixed_bilinear
end AdS5CFT4.SUSY.IIBSpin.Kosmann
