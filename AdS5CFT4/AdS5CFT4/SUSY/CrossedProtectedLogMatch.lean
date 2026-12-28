import AdS5CFT4.SUSY.CrossedProtectedAngular
import AdS5CFT4.SUSY.CrossedTwistTwoLog
import AdS5CFT4.SUSY.StrongLightconeCorner

/-! Independent crossed single stress-multiplet primary block log
sum vs. already integrated tree-SG residue in the double lightcone
corner. This is a comparison of selected sequential limits:
z→0 at fixed w, then w→1, not a simultaneous limit or an all-spin
crossed OPE interchange. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Real Filter Finset Matrix RChannel FreeCurrents Hahn
open scoped Topology Matrix

def directCrossed(N:ℕ)(z w:ℝ):I6→ℝ:=
 ![physicalOPE N 0*crossed 2 z w,physicalOPE N 1*crossed 1 z w,
   physicalOPE N 2*crossed 0 z w,0,0,0]

def protectedCrossed(N:ℕ)(z w:ℝ):I6→ℝ:=M13 *ᵥ directCrossed N z w

theorem actual_protected_crossed_log(N:ℕ){w:ℝ}(w0:0<w)(w1:w<1)(i:I6):
 Tendsto (fun z:ℝ=>protectedCrossed N z w i/(z^2*(-Real.log z))) (𝓝[>] 0)
 (𝓝 ((M13 *ᵥ directLog N) i*w/(1-w))):=by
 have A0:=(measured_log 2 (physicalOPE N 0) w0 w1).const_mul (M13 i 0)
 have A1:=(measured_log 1 (physicalOPE N 1) w0 w1).const_mul (M13 i 1)
 have A2:=(measured_log 0 (physicalOPE N 2) w0 w1).const_mul (M13 i 2)
 have T:=(A0.add A1).add A2
 convert T using 1
 · funext z
   unfold protectedCrossed directCrossed
   norm_num [mulVec,dotProduct,Fin.sum_univ_succ]
   ring
 · norm_num [directLog,mulVec,dotProduct,Fin.sum_univ_succ]
   ring

/-- Actual fixed-w crossed logarithm readout, followed by the
second endpoint after multiplying by 1−w. -/
def protectedLog(N:ℕ)(w:ℝ)(i:I6):ℝ:=(M13 *ᵥ directLog N) i*w/(1-w)

theorem protected_corner(N:ℕ)(i:I6):
 Tendsto (fun w:ℝ=>(1-w)*protectedLog N w i) (𝓝[<] 1)
 (𝓝 ((M13 *ᵥ directLog N) i)):=by
 have H:ContinuousAt (fun w:ℝ=>(M13 *ᵥ directLog N) i*w) 1:=by fun_prop
 have G:Tendsto (fun w:ℝ=>(M13 *ᵥ directLog N) i*w) (𝓝[<](1:ℝ))
   (𝓝 ((M13 *ᵥ directLog N) i*1)):=H.tendsto.mono_left nhdsWithin_le_nhds
 rw [mul_one] at G
 refine G.congr' ?_
 filter_upwards [ZeroBalanced.inUnit_eventually] with w hw
 unfold protectedLog
 field_simp [(sub_pos.mpr hw.2).ne']

/-- Independent SG scalar log-U residue, restored to its full
physical leading-twist z² coordinate normalization, multiplied
by the actual Ward channel. The 1/c in planar units is 4/N².
Since the crossed denominator uses −log z the readout has
an overall minus relative to the original sgWave coefficient. -/
def treeLog(N:ℕ)(w:ℝ)(i:I6):ℝ:=
 -(4/(N:ℝ)^2)*w^2*(sgWave (1-w)).re*wvec 0 w i

theorem tree_corner(N:ℕ)(i:I6):
 Tendsto (fun w:ℝ=>(1-w)*treeLog N w i) (𝓝[<] 1)
 (𝓝 ((8/(N:ℝ)^2)*wvec 0 1 i)):=by
 have R:Tendsto (fun w:ℝ=>1-w) (𝓝[<] 1) (𝓝[>] 0):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have H:ContinuousAt (fun w:ℝ=>1-w) 1:=by fun_prop
    have K:Tendsto (fun w:ℝ=>1-w) (𝓝[<](1:ℝ)) (𝓝 ((1:ℝ)-1)):=
      H.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using K
  · filter_upwards [ZeroBalanced.inUnit_eventually] with w hw
    exact sub_pos.mpr hw.2
 have J:=actual_strong_corner.comp R
 have C:Continuous (fun w:ℝ=> -(4/(N:ℝ)^2)*w^2*wvec 0 w i):=by
  fin_cases i <;>norm_num [wvec,lab,wardCoeff] <;>fun_prop
 have K:Tendsto (fun w:ℝ=> -(4/(N:ℝ)^2)*w^2*wvec 0 w i) (𝓝[<](1:ℝ))
   (𝓝 (-(4/(N:ℝ)^2)*1^2*wvec 0 1 i)):=
  C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have G:=K.mul J
 convert G using 1
 · funext w
   unfold treeLog Function.comp
   ring
 · ring

theorem actual_same_corner(N:ℕ)(hn:0<N)(i:I6):
 Tendsto (fun w:ℝ=>(1-w)*(treeLog N w i-protectedLog N w i)) (𝓝[<] 1) (𝓝 0):=by
 have T:=tree_corner N i
 have H:=protected_corner N i
 rw [physical_log_corner N hn,Pi.smul_apply,smul_eq_mul] at H
 have G:=T.sub H
 rw [sub_self] at G
 apply G.congr;intro w;ring

#print axioms actual_protected_crossed_log
#print axioms protected_corner
#print axioms tree_corner
#print axioms actual_same_corner
end AdS5CFT4.SUSY.LightconeTwistTwo
