import AdS5CFT4.Perturbative.KonishiSOvNormalization

/-! Selected first resonance of the reconstructed raw p=2 coefficient
in the 2026 SoV conjecture. Hold g and the source factors na, cb fixed:
this is an exact conditional local normalization identity, not a
finite-N avoided-crossing calculation or independent QSC continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def regularFirst(d g na cb:ℝ):ℝ:=
  na*cb*sqrt (d^2-1)*Gamma (4-d/2)*Gamma (3+d/2)/
    (tension g*ep*d*(d^2-4))

theorem isolated_minus_gamma {d:ℝ}(L:5<d)(U:d<7)(N:d≠6):
    Gamma (3-d/2)=Gamma (4-d/2)/(3-d/2):=by
  have A:3-d/2≠0:=by intro H;apply N;linarith
  rw [eq_div_iff A]
  have H:=Gamma_add_one A
  rw [show 3-d/2+1=4-d/2 by ring] at H
  rw [H,mul_comm]

theorem local_pole_removed(d g na cb:ℝ)(L:5<d)(U:d<7)(N:d≠6)(G:0<g):
    (6-d)*physicalC 2 d g na cb=regularFirst d g na cb:=by
  have A:3-d/2≠0:=by intro H;apply N;linarith
  have B:Gamma (4-d/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have C:Gamma (3+d/2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have D:d≠0:=by linarith
  have F:d^2-4≠0:=by nlinarith
  have T:tension g≠0:=by unfold tension;positivity
  have E:ep≠0:=by unfold ep;positivity
  have J:sqrt (d^2-1)≠0:=sqrt_ne_zero'.mpr (by nlinarith)
  unfold physicalC bottomNorm regularFirst minusG plusG
  norm_num [Gamma_one,show Gamma 3=2 by simp]
  rw [isolated_minus_gamma L U N]
  have H:6-d≠0:=sub_ne_zero.mpr N.symm
  field_simp [A,B,C,D,F,T,E,J,H] <;> ring_nf <;> field_simp [H] <;> ring

theorem regular_cont (g na cb:ℝ)(G:0<g):
    ContinuousAt (fun d=>regularFirst d g na cb) 6:=by
  have A:ContinuousAt (fun d:ℝ=>Gamma (4-d/2)) 6:=
    (hasDerivAt_Gamma_of_pos (show 0<(4:ℝ)-6/2 by norm_num)).continuousAt.comp
      (f:=fun d:ℝ=>4-d/2) (by fun_prop)
  have B:ContinuousAt (fun d:ℝ=>Gamma (3+d/2)) 6:=
    (hasDerivAt_Gamma_of_pos (show 0<(3:ℝ)+6/2 by norm_num)).continuousAt.comp
      (f:=fun d:ℝ=>3+d/2) (by fun_prop)
  have C:ContinuousAt (fun d:ℝ=>na*cb*sqrt (d^2-1)) 6:=by fun_prop
  have D:ContinuousAt (fun d:ℝ=>tension g*ep*d*(d^2-4)) 6:=
    (continuousAt_const.mul continuousAt_id).mul ((continuous_id.pow 2).sub continuous_const).continuousAt
  have T:tension g≠0:=by unfold tension;positivity
  have E:ep≠0:=by unfold ep;positivity
  unfold regularFirst
  exact ((C.mul A).mul B).div D
    (mul_ne_zero (mul_ne_zero (mul_ne_zero T E) (by norm_num)) (by norm_num))

theorem first_pole_value(g na cb:ℝ)(G:0<g):
    regularFirst 6 g na cb=5*sqrt 35/8*(na*cb)/(tension g*ep):=by
  have V:Gamma 6=120:=by norm_num [Nat.factorial]
  unfold regularFirst
  norm_num [Gamma_one,V]
  have T:tension g≠0:=by unfold tension;positivity
  have E:ep≠0:=by unfold ep;positivity
  field_simp [T,E] <;>ring

theorem physical_first_pole(g na cb:ℝ)(G:0<g):
    Tendsto (fun d:ℝ=>(6-d)*physicalC 2 d g na cb) (𝓝[≠] (6:ℝ))
      (𝓝 (5*sqrt 35/8*(na*cb)/(tension g*ep))):=by
  have H: Tendsto (fun d=>regularFirst d g na cb) (𝓝[≠] (6:ℝ))
      (𝓝 (regularFirst 6 g na cb)):=
    (regular_cont g na cb G).tendsto.mono_left nhdsWithin_le_nhds
  rw [first_pole_value g na cb G] at H
  refine H.congr' ?_
  have Z:Ioo (5:ℝ) 7∈𝓝 (6:ℝ):=Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds Z,self_mem_nhdsWithin (s:=({6}ᶜ:Set ℝ))] with d X Y
  exact (local_pole_removed d g na cb X.1 X.2 (by simpa using Y) G).symm

#print axioms local_pole_removed
#print axioms physical_first_pole
end AdS5CFT4.Perturbative.KonishiSOv
