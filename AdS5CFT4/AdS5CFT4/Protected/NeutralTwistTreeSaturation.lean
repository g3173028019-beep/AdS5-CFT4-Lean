import AdS5CFT4.Protected.NeutralTwistSingletTreeWeights
import AdS5CFT4.Perturbative.TwistTwoOPEPhysicalRows
import AdS5CFT4.Gauge.FreeWeylShear
/-! Comparison with the actual original free 2222 singlet Wick
projection: the leading ordinary-spin coefficients are precisely
2/3 times the charged ones in these conventions. The three
same-twist long families saturate every even spin ell≥4.
The spin-two remainder is the independently normalized stress
Ward coefficient of the actual free traceless multiplet. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open Real Filter Finset
open scoped Topology
open AdS5CFT4.SUSY.RChannel (freeCoeff)
open AdS5CFT4.Protected.HighSpin.FiniteOPE (treeA treeRow)
open AdS5CFT4.Perturbative.TwistTwoOPE (actual_tree_row)
open AdS5CFT4.Gauge

def leadingNeutral(d V U:ℝ):ℝ:=(-2*freeCoeff (4/d) U (U/V) (0,0)-1)/U

theorem actual_free_neutral_strip(d V U:ℝ)(hd:d≠0)(hV:V≠0)(hU:U≠0):
 leadingNeutral d V U=(2/(3*d))*(1+1/V)+
  U*(3+4/(d*V)+3/V^2)/60:=by
 simp only [leadingNeutral,freeCoeff]
 field_simp [hd,hV,hU]
 ring

theorem actual_free_neutral_limit(d:ℝ)(hd:d≠0){V:ℝ}(hV:0<V):
 Tendsto (leadingNeutral d V) (𝓝[>] (0:ℝ)) (𝓝 ((2/(3*d))*(1+1/V))):=by
 have E:ContinuousAt (fun U:ℝ=>(2/(3*d))*(1+1/V)+ U*(3+4/(d*V)+3/V^2)/60) 0:=by fun_prop
 have T:=E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
 simp only [zero_mul,zero_div,add_zero] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with U hU
 exact (actual_free_neutral_strip d V U hd hV.ne' (ne_of_gt hU)).symm

/-- All Taylor rows of the true collinear source 2/(3d)(1+1/V)
with z=1−V, not an assumed assignment of total singlet weights. -/
theorem actual_neutral_tree_rows(d:ℝ)(m:ℕ):
 (2/(3*d))*treeRow m=(2/(3*d))*(if m=0 then 2 else 1):=by
 by_cases h:m=0
 · subst m;simp [treeRow,treeA,AdS5CFT4.SUSY.PositiveBlock.coeff]
 · rw [actual_tree_row m (Nat.pos_of_ne_zero h),if_neg h]

def neutralRawTotal(d:ℝ)(ell:ℕ):ℝ:=2/(3*d)*treeA ell
def neutralRawLong(d:ℝ)(n:ℕ):ℝ:=
 4/d*(treeA (n+6)+treeA (n+4)*singletMiddle ((n:ℝ)+3)+treeA (n+2)*singletTop ((n:ℝ)+1))

theorem actual_all_three_saturated(d:ℝ)(n:ℕ):
 neutralRawLong d n=neutralRawTotal d (n+4):=by
 unfold neutralRawLong neutralRawTotal
 calc _= (4*(treeA (n+6)+treeA (n+4)*singletMiddle ((n:ℝ)+3)+treeA (n+2)*singletTop ((n:ℝ)+1)))/d:=by ring
      _=_:=by rw [all_three_tree_weights];ring

def measuredCT(N:ℕ):ℝ:=2*FreeWeyl.freeMultipletShear (Anomaly.adjointDim N) 1
def stressWardUnit(N:ℕ):ℝ:=(4*2/(3*(2*π^2)))^2/measuredCT N

lemma actual_CT_read(N:ℕ)(hN:0<N):measuredCT N=10*((N:ℝ)^2-1)/π^4:=by
 simpa [measuredCT] using FreeWeyl.su_free_CT N hN 1 one_ne_zero

/-- The ordinary unit spin-two block has an extra 2² tensor
normalization; its missing raw coefficient equals 1/4 of the
standard scalar dilation Ward square, with actual free C_T.
The Ward law itself is the physical input, not the C_T value. -/
theorem independent_stress_saturation(N:ℕ)(hN:2≤N):
 4*(neutralRawTotal ((N:ℝ)^2-1) 2-
 4/((N:ℝ)^2-1)*(treeA 4+treeA 2*singletMiddle 1))=stressWardUnit N:=by
 unfold neutralRawTotal stressWardUnit
 rw [actual_CT_read N (by omega)]
 have E:((N:ℝ)^2-1)≠0:=by nlinarith [show (2:ℝ)≤N by exact_mod_cast hN]
 have A:2/(3*((N:ℝ)^2-1))*treeA 2-
   4/((N:ℝ)^2-1)*(treeA 4+treeA 2*singletMiddle 1)=(2/45)/((N:ℝ)^2-1):=by
   rw [←low_spin_two_missing]
   field_simp [E]
 rw [A]
 field_simp [E,pi_ne_zero]
 ring

#print axioms actual_free_neutral_limit
#print axioms actual_all_three_saturated
#print axioms independent_stress_saturation
end AdS5CFT4.Protected.NeutralTwist
