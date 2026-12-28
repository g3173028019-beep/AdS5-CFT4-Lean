import AdS5CFT4.SUSY.MarginalShortResidueBlock
import AdS5CFT4.SUSY.MarginalSpinPositive
/-! Independently read the same shortening residue on every
actual scalar angular descendant coefficient. Positivity is
used only for the selected strict long packet; the parameter
extension to g≤0 is irrelevant to the right-hand limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter Set MarginalDescendant
open scoped Topology

def positiveWall(g:ℝ):ℝ:=if 0<g then g else 1
lemma positiveWall_pos(g:ℝ):0<positiveWall g:=by unfold positiveWall;split <;>positivity

def longPacket(a:ℝ)(l:ℕ)(g:ℝ):Packet where
 external:=a
 dim:=longWallDim l (positiveWall g)
 spin:=l
 unitarity:=by unfold longWallDim;linarith [positiveWall_pos g]

def nullPacket(a:ℝ)(l:ℕ):Packet where
 external:=a
 dim:=nullWallDim l
 spin:=l-1
 unitarity:=by
   unfold nullWallDim
   have H:((l-1:ℕ):ℝ)≤(l:ℝ):=by exact_mod_cast Nat.sub_le l 1
   linarith

lemma longPacket_read(a:ℝ)(l:ℕ){t:ℝ}(ht:0<t):
 h (longPacket a l t)=(l:ℝ)+1+t∧
 g (longPacket a l t)=t∧
 shiftParam (longPacket a l t)=(4-a)/2∧
 (longPacket a l t).dim=longWallDim l t∧
 (longPacket a l t).spin=l:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [h,g,shiftParam,longPacket,positiveWall,ht,longWallDim] <;>ring
lemma nullPacket_read(a:ℝ){l:ℕ}(hl:0<l):
 h (nullPacket a l)=(l:ℝ)+1∧g (nullPacket a l)=1∧
 shiftParam (nullPacket a l)=(4-a)/2∧(nullPacket a l).dim=nullWallDim l∧
 (nullPacket a l).spin=l-1:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;>simp [h,g,shiftParam,nullPacket,nullWallDim,Nat.cast_sub (by omega:1≤l)] <;>ring

def wallFactor(l n:ℕ)(t:ℝ):ℝ:=
 ((l:ℝ)+1)*(longWallDim l t-2)/(((n:ℝ)+l+1)*(longWallDim l t+n-2))
lemma wallFactor_read(a:ℝ)(l n:ℕ){t:ℝ}(ht:0<t):
 positiveFactor (longPacket a l t) n=wallFactor l n t:=by
 unfold positiveFactor wallFactor
 obtain ⟨_,_,_,A,B⟩:=longPacket_read a l ht
 rw [A,B]
lemma wallFactor_zero(a:ℝ){l:ℕ}(hl:0<l)(n:ℕ):
 wallFactor l n 0=positiveFactor (nullPacket a l) n:=by
 unfold wallFactor positiveFactor longWallDim nullPacket nullWallDim
 simp only [Nat.cast_sub (by omega:1≤l),Nat.cast_one,mul_zero,add_zero]
 have H:0<(n:ℝ)+l:=by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast hl)
 have J:0<(n:ℝ)+l+1:=by positivity
 congr 1 <;>ring
lemma wallFactor_contAt{l:ℕ}(hl:0<l)(n:ℕ):ContinuousAt (wallFactor l n) 0:=by
 unfold wallFactor longWallDim
 have H:0<(n:ℝ)+l:=by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast hl)
 exact (by fun_prop:ContinuousAt (fun t:ℝ=>((l:ℝ)+1)*((l:ℝ)+2+2*t-2)) 0).div
   (by fun_prop) (mul_ne_zero (by positivity) (by linarith))

theorem actual_angular_coeff_residue(a:ℝ){l:ℕ}(hl:0<l)(n:ℕ):
 Tendsto (fun t:ℝ=>2*t*scalarCoeff (longPacket a l t) n) rightZero
     (𝓝 (((4-a)/2)^2*scalarCoeff (nullPacket a l) n)):=by
 let s:ℝ:=(4-a)/2
 let h0:ℝ:=(l:ℝ)+1
 let k:ℕ:=n+(l-1)
 have P:0<h0:=by unfold h0;positivity
 have C:ContinuousAt (fun t:ℝ=>coeff (h0+t) s n) 0:=
   (mixedCoeff_contAt P s n).comp_of_eq (continuousAt_const.add continuousAt_id) (by simp)
 have TA:=(wallFactor_contAt hl n).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 have TB:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 have L:=actual_lowResidue_limit s k
 have W:=TA.mul TB |>.mul L
 have E:wallFactor l n 0*coeff (h0+0) s n*(s^2*coeff 1 s k)=
    s^2*scalarCoeff (nullPacket a l) n:=by
    rw [wallFactor_zero a hl,actual_scalar_coeff_positive_factor]
    unfold direct A B
    obtain ⟨H,G,S,_,K⟩:=nullPacket_read a hl
    rw [H,G,S,K,add_zero]
    unfold h0 s k
    ring
 rw [E] at W
 apply W.congr'
 filter_upwards [wall_interval_eventually] with t ht
 rw [actual_scalar_coeff_positive_factor]
 unfold direct A B
 obtain ⟨H,G,S,_,K⟩:=longPacket_read a l ht.1
 rw [H,G,S,K]
 change wallFactor l n t*coeff (h0+t) s n*lowResidue t s k=
      2*t*(positiveFactor (longPacket a l t) n*(coeff (h0+t) s n*coeff t s (n+l)))
 rw [wallFactor_read a l n ht.1,←actual_lowResidue_coeff ht.1 s k,show k+1=n+l by unfold k;omega]
 ring
#print axioms actual_angular_coeff_residue
end AdS5CFT4.SUSY.MarginalSpin
