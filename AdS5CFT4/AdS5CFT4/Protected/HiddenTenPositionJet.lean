import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Literal position-space charge Taylor readout of the hidden
ten-dimensional lift. Each four-linear auxiliary coefficient
comes from one of the three opposite-edge matchings already
proved in HiddenTenChargeJet. Their scalar scale factors from
the original w_ij distances are (1−c s)(1−t). The actual mixed
derivative is c(h'(1)+h''(1)), not an assigned differential
operator. Local C² smoothness of the seed along the scale paths
is explicit. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Real Filter Set
open scoped Topology

def pairPath(c s t:ℝ):ℝ:=(1-c*s)*(1-t)

lemma derivative_pair_path(c t:ℝ):
 HasDerivAt (fun s=>pairPath c s t) (-c*(1-t)) 0:=by
 have H:=(((hasDerivAt_id (0:ℝ)).const_mul c).const_sub 1).mul_const (1-t)
 simpa [pairPath] using H

theorem actual_pair_first(h hp:ℝ→ℝ)(c t:ℝ)
 (H:HasDerivAt h (hp (1-t)) (1-t)):
 HasDerivAt (fun s=>h (pairPath c s t)) (-c*(1-t)*hp (1-t)) 0:=by
 have E:(1-t)=pairPath c 0 t:=by simp [pairPath]
 have Q:=HasDerivAt.scomp_of_eq (x:=(0:ℝ)) H (derivative_pair_path c t) E
 simpa only [Function.comp_def,smul_eq_mul] using Q

/-- Actual local mixed auxiliary derivative, with the intermediate
first derivative evaluated at every nearby t. -/
theorem actual_pair_mixed(h hp:ℝ→ℝ)(hpp c:ℝ)
 (H:∀l∈Ioo (1/2:ℝ) (3/2),HasDerivAt h (hp l) l)
 (H2:HasDerivAt hp hpp 1):
 HasDerivAt (fun t=>deriv (fun s=>h (pairPath c s t)) 0) (c*(hp 1+hpp)) 0:=by
 have E:(fun t=>deriv (fun s=>h (pairPath c s t)) 0)=ᶠ[𝓝 (0:ℝ)]
  (fun t=>-c*(1-t)*hp (1-t)):=by
  filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ)<0 by norm_num) (show 0<1/2 by norm_num)] with t T
  have T':1-t∈Ioo (1/2:ℝ) (3/2):=⟨by linarith [T.2],by linarith [T.1]⟩
  exact (actual_pair_first h hp c t (H _ T')).deriv
 have A:HasDerivAt (fun t:ℝ=>1-t) (-1) 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
 have B:HasDerivAt (fun t=>hp (1-t)) (-hpp) 0:=by
  have H':HasDerivAt hp hpp (1-(0:ℝ)):=by simpa using H2
  have Q:=H'.comp 0 A
  exact Q.congr_deriv (by simp [smul_eq_mul])
 have D:HasDerivAt (fun t=>-c*(1-t)*hp (1-t)) (c*(hp 1+hpp)) 0:=by
  convert (A.const_mul (-c)).mul B using 1
  simp;ring
 exact D.congr_of_eventuallyEq E

/-- Three scalar paths of the exact lifted cross-ratios in Eq.5.13:
(12,34) changes U and the dimension-four external factor,
(23,14) changes V, and (13,24) changes both inversely. -/
def pathA(G:ℝ→ℝ→ℝ)(U V l:ℝ):ℝ:=G (U*l) V/l^4
def pathB(G:ℝ→ℝ→ℝ)(U V l:ℝ):ℝ:=G U (V*l)
def pathC(G:ℝ→ℝ→ℝ)(U V l:ℝ):ℝ:=G (U/l) (V/l)

lemma pathA_read(G:ℝ→ℝ→ℝ)(U V g1:ℝ)(H:HasDerivAt (fun l=>G (U*l) V) g1 1):
 HasDerivAt (pathA G U V) (g1-4*G U V) 1:=by
 have D:HasDerivAt (fun l:ℝ=>l^4) 4 1:=by
  convert (hasDerivAt_id (1:ℝ)).pow 4 using 1 <;>norm_num [Pi.pow_apply]
  rfl
 convert H.div D (by norm_num) using 1
 · rfl
 · simp;ring

/-- Actual 2233 coefficient with only auxiliary a3a4 nonzero:
the original prefactor and U displacement produce 4−U∂U. -/
theorem position_2233(G:ℝ→ℝ→ℝ)(U V g1:ℝ)
 (H:HasDerivAt (fun l=>G (U*l) V) g1 1):
 HasDerivAt (fun z=>pathA G U V (1-z)) (4*G U V-g1) 0:=by
 have F:=pathA_read G U V g1 H
 have D:HasDerivAt (fun z:ℝ=>1-z) (-1) 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
 have F':HasDerivAt (pathA G U V) (g1-4*G U V) (1-(0:ℝ)):=by simpa using F
 have Q:=F'.comp 0 D
 exact Q.congr_deriv (by simp [smul_eq_mul])

def pairMixed(h:ℝ→ℝ)(c:ℝ):ℝ:=deriv (fun t=>deriv (fun s=>h (pairPath c s t)) 0) 0

def lifted3333(G:ℝ→ℝ→ℝ)(U V S T:ℝ):ℝ:=
 (U/S)*(pairMixed (pathA G U V) (S/U)+
        pairMixed (pathB G U V) (T/V)+
        pairMixed (pathC G U V) 1)

theorem position_3333(G:ℝ→ℝ→ℝ)(U V S T:ℝ)(HU:U≠0)(HS:S≠0)
 (A B C:ℝ→ℝ)(a2 b2 c2:ℝ)
 (HA:∀l∈Ioo (1/2:ℝ) (3/2),HasDerivAt (pathA G U V) (A l) l)
 (HB:∀l∈Ioo (1/2:ℝ) (3/2),HasDerivAt (pathB G U V) (B l) l)
 (HC:∀l∈Ioo (1/2:ℝ) (3/2),HasDerivAt (pathC G U V) (C l) l)
 (HA2:HasDerivAt A a2 1)(HB2:HasDerivAt B b2 1)(HC2:HasDerivAt C c2 1):
 lifted3333 G U V S T=(A 1+a2)+(U*T/(S*V))*(B 1+b2)+(U/S)*(C 1+c2):=by
 unfold lifted3333 pairMixed
 rw [(actual_pair_mixed _ A a2 (S/U) HA HA2).deriv,
  (actual_pair_mixed _ B b2 (T/V) HB HB2).deriv,
  (actual_pair_mixed _ C c2 1 HC HC2).deriv]
 field_simp [HU,HS] <;>ring

#print axioms actual_pair_mixed
#print axioms position_2233
#print axioms position_3333
end AdS5CFT4.Protected.HiddenTen
