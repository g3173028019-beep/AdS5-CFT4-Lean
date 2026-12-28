import AdS5CFT4.SUSY.RChannelStressCrossMatrix

/-! Direct check of the crossing matrices on the actual six
measured Wick coefficients and the concrete Ward polynomial
coefficient vector. At 13 crossing the scalar dynamical
coefficient must separately obey v²h=u²h'. At 12 the Wick
data simply exchange X and Y. No interacting h is solved. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected
open AdS5CFT4.SUSY.PhysicalWard
open AdS5CFT4.Protected.StressWick

abbrev Source4:=Fin 4→StressWick.Y
def pairProducts(Y:Source4):Fin 3→ℂ:=
 ![pol (Y 0) (Y 1)*pol (Y 2) (Y 3),
 pol (Y 0) (Y 2)*pol (Y 1) (Y 3),
 pol (Y 0) (Y 3)*pol (Y 1) (Y 2)]
lemma pol_sym(a b:StressWick.Y):pol a b=pol b a:=by
 unfold pol;apply Finset.sum_congr rfl;intro i _;ring
lemma source_swap13(Y:Source4):
 pairProducts (Y ∘ Equiv.swap (0:Fin 4) 2)=![pairProducts Y 2,pairProducts Y 1,pairProducts Y 0]:=by
 funext i
 fin_cases i <;>norm_num [pairProducts,Function.comp_def,Equiv.swap_apply_def] <;>
  simp [pol_sym] <;>ring
lemma source_pair_products(a b:ℝ):
 pairProducts (sources (a:ℂ) (b:ℂ))=
 ![(4:ℂ),((4*rs a b:ℝ):ℂ),((4*rt a b:ℝ):ℂ)]:=by
 obtain ⟨N,S,T⟩:=measured_sources (a:ℂ) (b:ℂ)
 have E:pol (sources a b 0) (sources a b 2)*pol (sources a b 1) (sources a b 3)=4*((a:ℂ)*b):=by
  unfold StressWick.sigma at S
  rw [N] at S
  linear_combination 4*S
 have F:pol (sources a b 0) (sources a b 3)*pol (sources a b 1) (sources a b 2)=4*((1-(a:ℂ))*(1-(b:ℂ))):=by
  unfold StressWick.tau at T
  rw [N] at T
  linear_combination 4*T
 funext i;fin_cases i <;>norm_num [pairProducts,rs,rt,N,E,F] <;>push_cast <;>ring

def fvec(ξ X Y:ℝ):I6→ℝ:=fun i=>freeCoeff ξ X Y (lab i)
def wvec(z w:ℝ):I6→ℝ:=fun i=>wardCoeff z w (lab i)

theorem free_swap12(ξ X Y:ℝ):
 M12 *ᵥ fvec ξ Y X=fvec ξ X Y:=by
 funext i;fin_cases i <;>norm_num [fvec,lab,M12,freeCoeff,mulVec,dotProduct,Fin.sum_univ_succ] <;>ring

theorem free_swap13(ξ X Y:ℝ)(hY:Y≠0):
 Y^2 • (M13 *ᵥ fvec ξ (X/Y) (1/Y))=fvec ξ X Y:=by
 funext i;fin_cases i <;>norm_num [fvec,lab,M13,freeCoeff,mulVec,dotProduct,Fin.sum_univ_succ] <;>
  field_simp [hY] <;>ring

theorem ward_swap13(z w:ℝ):
 M13 *ᵥ wvec (1-z) (1-w)=wvec z w:=by
 funext i;fin_cases i <;>norm_num [wvec,lab,M13,wardCoeff,mulVec,dotProduct,Fin.sum_univ_succ] <;>ring

lemma free_physical13(ξ z w:ℝ)(hu:z*w≠0)(hv:(1-z)*(1-w)≠0):
 ((1-z)*(1-w))^2 • fvec ξ (z*w) (z*w/((1-z)*(1-w)))=
 (z*w)^2 • (M13 *ᵥ fvec ξ ((1-z)*(1-w)) (((1-z)*(1-w))/(z*w))):=by
 have hy:=div_ne_zero hu hv
 have hz:=left_ne_zero_of_mul hu;have hw:=right_ne_zero_of_mul hu
 have hz1:=left_ne_zero_of_mul hv;have hw1:=right_ne_zero_of_mul hv
 have E:=free_swap13 ξ (z*w) (z*w/((1-z)*(1-w))) hy
 rw [show z*w/(z*w/((1-z)*(1-w)))=(1-z)*(1-w) by field_simp [hu,hv,hz,hw,hz1,hw1] <;>ring,
     show 1/(z*w/((1-z)*(1-w)))=((1-z)*(1-w))/(z*w) by field_simp [hu,hv,hz,hw,hz1,hw1] <;>ring] at E
 rw [←E,smul_smul]
 congr 1
 field_simp [hv,hz1,hw1] <;>ring

def fullVec(ξ z w h:ℝ):I6→ℝ:=
 fvec ξ (z*w) (z*w/((1-z)*(1-w)))+h • wvec z w

/-- Exact six measured R-channel crossing defect: Ward
kinematics reduce it to a single dynamical scalar gap. -/
theorem full_defect13(ξ z w h hp:ℝ)(hu:z*w≠0)(hv:(1-z)*(1-w)≠0):
 ((1-z)*(1-w))^2 • fullVec ξ z w h-
 (z*w)^2 • (M13 *ᵥ fullVec ξ (1-z) (1-w) hp)=
 (((1-z)*(1-w))^2*h-(z*w)^2*hp) • wvec z w:=by
 unfold fullVec
 have K:((1-(1-z))*(1-(1-w)))=z*w:=by ring
 rw [K]
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,ward_swap13,smul_add,smul_add,smul_smul,smul_smul,
  free_physical13 ξ z w hu hv,sub_smul]
 abel

theorem full_crossing_iff(ξ z w h hp:ℝ)(hu:z*w≠0)(hv:(1-z)*(1-w)≠0):
 (((1-z)*(1-w))^2 • fullVec ξ z w h=
 (z*w)^2 • (M13 *ᵥ fullVec ξ (1-z) (1-w) hp))
 ↔ ((1-z)*(1-w))^2*h=(z*w)^2*hp:=by
 rw [←sub_eq_zero,full_defect13 ξ z w h hp hu hv]
 constructor
 · intro E
   have N:wvec z w 5≠0:=by
    norm_num [wvec,lab,wardCoeff]
    exact ⟨right_ne_zero_of_mul hu,left_ne_zero_of_mul hu⟩
   have F:=congrFun E 5
   change (((1-z)*(1-w))^2*h-(z*w)^2*hp)*wvec z w 5=0 at F
   exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_right N)
 · intro E;rw [E,sub_self,zero_smul]

#print axioms source_swap13
#print axioms source_pair_products
#print axioms free_swap13
#print axioms ward_swap13
#print axioms full_crossing_iff
end AdS5CFT4.SUSY.RChannel
