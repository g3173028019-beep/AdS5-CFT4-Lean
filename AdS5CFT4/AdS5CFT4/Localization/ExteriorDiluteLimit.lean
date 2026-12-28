import AdS5CFT4.Localization.ExteriorDiluteMeasure
import AdS5CFT4.Localization.PlanarDefect
/-! The actual U(N) exterior Wilson in the dilute regime k_N²/N→0
at fixed nonnegative 't Hooft coupling. The true weighted
no-collision probability and its uniform reference both tend to one. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute
open FermiSpectrum ExteriorWilson

def source(N:ℕ)(u:ℝ):ℝ:=sqrt (u/N)
def weightedProb(N k:ℕ)(u:ℝ):ℝ:=prob univ (eig N (source N u)) k
def uniformProb(N k:ℕ):ℝ:=prob (univ:Finset (Fin N)) (fun _=>1) k

theorem first_limit(u:ℝ)(U:0≤u):
    Tendsto (fun N:ℕ=>wilson N (source N u)) atTop (𝓝 (planarL (2*sqrt u))):=by
  have H:=wilson_planar_semicircle u U
  simpa [source,planarL,show (2:ℝ)*sqrt u/2=sqrt u by ring] using H

theorem second_limit(u:ℝ)(U:0≤u):
    Tendsto (fun N:ℕ=>wilson N (2*source N u)) atTop (𝓝 (planarL (2*sqrt (4*u)))):=by
  have H:=first_limit (4*u) (by positivity)
  apply H.congr
  intro N
  unfold source
  rw [show 4*u/(N:ℝ)=4*(u/(N:ℝ)) by ring,sqrt_mul (by norm_num)]
  norm_num

lemma error_limit(u:ℝ)(U:0≤u)(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>(k N:ℝ)^2*collision univ (eig N (source N u))) atTop (𝓝 0):=by
  have A:=second_limit u U
  have B:0<planarL (2*sqrt u):=planarL_pos _
  have R:=A.div ((first_limit u U).pow 2) (pow_pos B _).ne'
  have T:=K.mul R
  rw [zero_mul] at T
  apply squeeze_zero' (Eventually.of_forall (fun N=>mul_nonneg (sq_nonneg _) (collision_nonneg _ _))) _ T
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  have E:=mul_le_mul_of_nonneg_left (actual_collision_bound N0 (source N u)) (sq_nonneg (k N:ℝ))
  have J:(k N:ℝ)^2*(wilson N (2*source N u)/((N:ℝ)*(wilson N (source N u))^2))=
      ((k N:ℝ)^2/(N:ℝ))*(wilson N (2*source N u)/(wilson N (source N u))^2):=by ring
  rwa [J] at E

theorem weighted_limit(u:ℝ)(U:0≤u)(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>weightedProb N (k N) u) atTop (𝓝 1):=by
  have T:=(error_limit u U k K).const_sub 1
  rw [sub_zero] at T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    have H:=dilute_bound univ (eig N (source N u)) (fun i _=>eig_nonneg N _ i)
      (actual_total_pos N0 _) (k N)
    change 1-(k N:ℝ)^2*collision univ (eig N (source N u))≤weightedProb N (k N) u
    unfold weightedProb
    have Q:((k N:ℝ)*((k N:ℝ)-1)/2)≤(k N:ℝ)^2:=by nlinarith only [sq_nonneg (k N:ℝ),show (0:ℝ)≤k N by positivity]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right Q (collision_nonneg _ _)) 1).trans H
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    exact all_prob_upper univ (eig N (source N u)) (fun i _=>eig_nonneg N _ i)
      (actual_total_pos N0 _) _

theorem uniform_limit(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>uniformProb N (k N)) atTop (𝓝 1):=by
  have T:=K.const_sub 1
  rw [sub_zero] at T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    have S:0<total (univ:Finset (Fin N)) (fun _=>1):=by unfold total;simpa using (show (0:ℝ)<N by exact_mod_cast N0)
    have H:=dilute_bound (univ:Finset (Fin N)) (fun _=>1) (fun i _=>by norm_num) S (k N)
    rw [uniform_collision N0] at H
    change 1-(k N:ℝ)^2/(N:ℝ)≤uniformProb N (k N)
    unfold uniformProb
    have Q:((k N:ℝ)*((k N:ℝ)-1)/2)≤(k N:ℝ)^2:=by nlinarith only [sq_nonneg (k N:ℝ),show (0:ℝ)≤k N by positivity]
    rw [div_eq_mul_inv,←one_div]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right Q (by positivity:0≤1/(N:ℝ))) 1).trans H
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    have S:0<total (univ:Finset (Fin N)) (fun _=>1):=by unfold total;simpa using (show (0:ℝ)<N by exact_mod_cast N0)
    exact all_prob_upper (univ:Finset (Fin N)) (fun _=>1) (fun i _=>by norm_num) S _

def ratioU(N k:ℕ)(u:ℝ):ℝ:=(extU N k (source N u)/(N.choose k:ℝ))/(wilson N (source N u))^k

theorem actual_ratio{N k:ℕ}(N0:0<N)(K:k≤N)(u:ℝ):
    weightedProb N k u/uniformProb N k=ratioU N k u:=by
  unfold weightedProb uniformProb ratioU
  rw [uniform_prob,prob,actual_elem,actual_total N0,mul_pow]
  have A:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have B:wilson N (source N u)≠0:=(wilson_positive N0 _).ne'
  have C:(N.choose k:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos K).ne'
  have D:(k.factorial:ℝ)≠0:=by positivity
  field_simp [A,B,C,D] <;> ring

theorem dilute_U_limit(u:ℝ)(U:0≤u)(k:ℕ → ℕ)
    (K:Tendsto (fun N:ℕ=>(k N:ℝ)^2/(N:ℝ)) atTop (𝓝 0))
    (KN:∀ᶠ N in atTop,k N≤N):
    Tendsto (fun N:ℕ=>ratioU N (k N) u) atTop (𝓝 1):=by
  have H:=(weighted_limit u U k K).div (uniform_limit k K) one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),KN] with N N0 K0
  exact actual_ratio N0 K0 u

#print axioms dilute_U_limit
end AdS5CFT4.Localization.ExteriorDilute
