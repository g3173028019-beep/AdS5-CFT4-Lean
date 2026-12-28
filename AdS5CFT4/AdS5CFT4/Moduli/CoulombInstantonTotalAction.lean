import AdS5CFT4.Moduli.CoulombInstantonSingularDensity
import AdS5CFT4.Moduli.CoulombInstantonScalarIntegral
import AdS5CFT4.Localization.BPSTDictionary
/-! Actual fixed BPST gauge action and selected commuting scalar
size lifting. The original selfdual gauge field is not varied;
therefore no full constrained-instanton coupled solution or
quantum measure is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS5CFT4.Protected.Witten
open Real MeasureTheory
open scoped BigOperators

theorem actual_singular_gauge_integral {ρ g:ℝ}(rp:0<ρ)(gp:0<g):
    (1/(4*g^2))*(∫x:E4,singularSumF2 ρ (fun i=>x i))=8*π^2/g^2:=by
  have H:=AdS5CFT4.Localization.BPSTDictionary.yang_mills rp gp (0:E4)
  have E:(fun x:E4=>singularSumF2 ρ (fun i=>x i)) =ᵐ[volume]
      (fun x:E4=>sumF2 ρ (AdS5CFT4.Localization.BPSTDictionary.q 0 x)):=by
    filter_upwards [volume.ae_ne (0:E4)] with x hx
    have K:n2 (fun i=>x i)=‖x‖^2:=by rw [EuclideanSpace.real_norm_sq_eq];rfl
    have xp:0<n2 (fun i=>x i):=by rw [K];exact sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [actual_singular_equals_regular rp _ xp]
    congr 1
    funext i
    simp [AdS5CFT4.Localization.BPSTDictionary.q]
  rw [integral_congr_ae E]
  exact H

def multiScalar(ρ:ℝ)(v:Fin 6→ℝ)(c:Color)(x:X)(I:Fin 6)(a:Fin 3):ℝ:=
  scalarProfile ρ (fun i=>v I*c i) x a

theorem actual_commuting_profiles(ρ:ℝ)(v:Fin 6→ℝ)(c:Color)(x:X)(I J:Fin 6)(a:Fin 3):
    cross (multiScalar ρ v c x I) (multiScalar ρ v c x J) a=0:=by
  unfold multiScalar scalarProfile
  fin_cases a <;>norm_num [cross,AdS4CFT3.OneLoop.Frame.eps,Fin.sum_univ_three] <;>ring

def totalFixedAction(ρ g:ℝ)(v:Fin 6→ℝ)(c:Color):ℝ:=
  (1/(4*g^2))*(∫x:E4,singularSumF2 ρ (fun i=>x i))+
  ∑I:Fin 6,liftingAction ρ g (fun a=>v I*c a)

theorem actual_multiscalar_action {ρ g:ℝ}(rp:0<ρ)(gp:0<g)(v:Fin 6→ℝ)(c:Color):
    totalFixedAction ρ g v c=8*π^2/g^2+
      2*π^2*ρ^2/g^2*(∑I:Fin 6,(v I)^2)*scalarSq c:=by
  unfold totalFixedAction
  rw [actual_singular_gauge_integral rp gp]
  simp_rw [actual_lifting_action rp gp]
  have E(I:Fin 6):scalarSq (fun a=>v I*c a)=(v I)^2*scalarSq c:=by
    unfold scalarSq
    simp_rw [mul_pow,←Finset.mul_sum]
  simp_rw [E]
  congr 1
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I _
  ring

#print axioms actual_singular_gauge_integral
#print axioms actual_commuting_profiles
#print axioms actual_multiscalar_action
end AdS5CFT4.Moduli.CoulombInstanton
