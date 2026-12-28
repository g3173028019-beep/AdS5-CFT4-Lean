import AdS5CFT4.Moduli.CoulombRankDeficientBend
import AdS5CFT4.Moduli.CoulombThresholdPolarRead
import AdS5CFT4.Moduli.CoulombThresholdFiniteProbes
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
open StaticForce MultiPhoton CoulombThreshold Real Finset Set Filter
open scoped BigOperators Topology

def bend01:RootPair 3:=⟨(0,1),by decide⟩
def bend12:RootPair 3:=⟨(1,2),by decide⟩
def bend02:RootPair 3:=⟨(0,2),by decide⟩
lemma root_three_enum(r:RootPair 3):r=bend01 ∨ r=bend12 ∨ r=bend02:=by
 rcases r with ⟨⟨i,j⟩,h⟩
 fin_cases i <;>fin_cases j <;>simp [bend01,bend12,bend02] at * <;> norm_num at h
lemma root_three_univ:(univ:Finset (RootPair 3))={bend01,bend12,bend02}:=by
 ext r
 simp only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_singleton]
 exact root_three_enum r

def bendDirection(t:ℝ):RealSix:=fun I=>if I=0 then -1 else if I=1 then -t else 0
lemma root_bend01(t:ℝ):rootD (shifted rankOneVac transverseBend t) bend01=bendDirection t:=by
 ext I
 by_cases h:I=0 <;>by_cases k:I=1 <;>
  norm_num [rootD,displacement,bend01,shifted,rankOneVac,transverseBend,lineIndex,bendIndex,bendDirection,h,k] <;>ring
lemma root_bend12(t:ℝ):rootD (shifted rankOneVac transverseBend t) bend12=bendDirection (-t):=by
 ext I
 by_cases h:I=0 <;>by_cases k:I=1 <;>
  norm_num [rootD,displacement,bend12,shifted,rankOneVac,transverseBend,lineIndex,bendIndex,bendDirection,h,k] <;>ring
lemma bend_roots_nonzero(t:ℝ)(r:RootPair 3):rootD (shifted rankOneVac transverseBend t) r≠0:=by
 intro e
 have H:=congrFun e 0
 rcases root_three_enum r with h|h|h <;>subst r <;>
  norm_num [rootD,displacement,bend01,bend12,bend02,shifted,rankOneVac,transverseBend,lineIndex,bendIndex] at H

def bendWeight(t:ℝ):ℝ:=(1-t)^4/(1+t^2)^2
theorem true_bend_polar_weight(t:ℝ):transverseWeight (bendDirection t) (probePair 0 1)=bendWeight t:=by
 have D:bendDirection t≠0:=by intro e;have H:=congrFun e 0;norm_num [bendDirection] at H
 have S:massSq (bendDirection t)=1+t^2:=by
  simp [massSq,bendDirection,Fin.sum_univ_succ] <;>ring
 have Q:massSq (probePair 0 1)=2:=by norm_num [massSq,probePair,basisProbe,Pi.add_apply,Fin.sum_univ_succ]
 have V:(dot (unitD (bendDirection t)) (probePair 0 1))^2=(1+t)^2/(1+t^2):=by
  rw [probe_pair_dot]
  simp only [unitD,S]
  simp [bendDirection,←add_div]
  rw [div_pow,sq_sqrt (by positivity:0≤1+t^2)]
  ring
 rw [transverseWeight_formula D,Q,V]
 unfold bendWeight
 field_simp [show 1+t^2≠0 by positivity] <;>ring
lemma bendWeight_jet:HasDerivAt bendWeight (-4) 0:=by
 have F:=(((hasDerivAt_id (0:ℝ)).const_sub 1).pow 4)
 have H:=(((hasDerivAt_id (0:ℝ)).pow 2).const_add 1).pow 2
 convert F.div H (by norm_num) using 1 <;> norm_num [bendWeight] <;> rfl

def adjacentThreshold(g t:ℝ):ℝ:=4*g^2*(1+t^2)
def bendGroupWeight(g t:ℝ):ℝ:=weightedAt (CoulombThreshold.rootMass g (shifted rankOneVac transverseBend t))
 (fun r=>transverseWeight (rootD (shifted rankOneVac transverseBend t) r) (probePair 0 1)) (adjacentThreshold g t)
theorem actual_bend_group{g t:ℝ}(gp:0<g)(ht:|t|<1):bendGroupWeight g t=bendWeight t+bendWeight (-t):=by
 obtain ⟨M1,M2,M3⟩:=actual_bend_adjacent gp t
 have E1:4*CoulombThreshold.rootMass g (shifted rankOneVac transverseBend t) bend01^2=adjacentThreshold g t:=by
  unfold CoulombThreshold.rootMass adjacentThreshold bend01;rw [M1];ring
 have E2:4*CoulombThreshold.rootMass g (shifted rankOneVac transverseBend t) bend12^2=adjacentThreshold g t:=by
  unfold CoulombThreshold.rootMass adjacentThreshold bend12;rw [M2];ring
 have E3:4*CoulombThreshold.rootMass g (shifted rankOneVac transverseBend t) bend02^2≠adjacentThreshold g t:=by
  unfold CoulombThreshold.rootMass adjacentThreshold bend02;rw [M3]
  intro e
  have H:(4*g^2)*4=(4*g^2)*(1+t^2):=by linear_combination e
  have Q:=mul_left_cancel₀ (by positivity:4*g^2≠0) H
  have J:=mul_pos (show 0<1-t by linarith [(abs_lt.mp ht).2]) (show 0<1+t by linarith [(abs_lt.mp ht).1])
  nlinarith
 have N1:bend01∉({bend12,bend02}:Finset (RootPair 3)):=by simp [bend01,bend12,bend02]
 have N2:bend12∉({bend02}:Finset (RootPair 3)):=by simp [bend12,bend02]
 unfold bendGroupWeight weightedAt
 rw [root_three_univ,sum_insert N1,sum_insert N2,sum_singleton,if_pos E1,if_pos E2,if_neg E3,add_zero]
 dsimp only
 rw [
  root_bend01,root_bend12,true_bend_polar_weight,true_bend_polar_weight]
theorem actual_group_first_order_zero{g:ℝ}(gp:0<g):HasDerivAt (bendGroupWeight g) 0 0:=by
 have H:HasDerivAt (fun t:ℝ=>bendWeight t+bendWeight (-t)) 0 0:=by
  have B:HasDerivAt bendWeight (-4) (-(0:ℝ)):=by simpa using bendWeight_jet
  convert bendWeight_jet.add (B.comp 0 ((hasDerivAt_id (0:ℝ)).neg)) using 1 <;> norm_num <;> rfl
 apply H.congr_of_eventuallyEq
 have E:∀ᶠ t:ℝ in 𝓝 0,|t|<1:=(continuous_abs.continuousAt (x:=(0:ℝ))).tendsto (Iio_mem_nhds (by norm_num:|(0:ℝ)|<1))
 filter_upwards [E] with t ht
 exact actual_bend_group gp ht
theorem actual_bend_polar_cusp{g t:ℝ}(gp:0<g)(ht:|t|<1)(B:RootPair 3→FullScalarFrame)
 (hb:framesAdapted (shifted rankOneVac transverseBend t) B)(c:ℝ):
 Tendsto (polarCusp g (shifted rankOneVac transverseBend t) B (probePair 0 1) c (adjacentThreshold g t)) (𝓝[>]0)
 (𝓝 ((bendWeight t+bendWeight (-t))/(16*π^2*sqrt (adjacentThreshold g t)))):=by
 have J:=physical_polarized_cusp g (shifted rankOneVac transverseBend t) (bend_roots_nonzero t) B hb (probePair 0 1) c
  (S:=adjacentThreshold g t) (by unfold adjacentThreshold;positivity)
 change Tendsto _ _ (𝓝 (bendGroupWeight g t/(16*π^2*sqrt (adjacentThreshold g t)))) at J
 rwa [actual_bend_group gp ht] at J
#print axioms actual_group_first_order_zero
#print axioms actual_bend_polar_cusp
end AdS5CFT4.Moduli.DistanceGeometry.Infinitesimal
