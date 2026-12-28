import AdS5CFT4.Localization.SchurWilsonTableaux
import AdS5CFT4.Localization.AnisotropicWilsonFiniteSum
/-! # Arbitrary-irrep fixed-rank strong circular Wilson slope
For a genuine Young diagram (column heights antitone, ≤N), the
semistandard-tableau character is the physical representation input.
The actual Gaussian Cartan integral of this finite positive sum is
used without approximating by its largest term at finite coupling.
The SU(N) projection removes the same common center charge from all
weights. The strong limit here is fixed finite N, not a D-brane saddle. -/
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SchurWilsonTableaux
open AnisotropicWilson

def normFactor{c:ℕ}(h:Fin c→ℕ)(N:ℕ):ℝ:=(Fintype.card (Tableau h N):ℝ)*partition N
def irrepU{c:ℕ}(h:Fin c→ℕ)(N:ℕ)(t:ℝ):ℝ:=
  (∑f:Tableau h N,sourceIntegral (scaled (weight f) t))/normFactor h N
def irrepSU{c:ℕ}(h:Fin c→ℕ)(N:ℕ)(t:ℝ):ℝ:=
  (∑f:Tableau h N,sourceIntegral (scaled (traceFree (weight f)) t))/normFactor h N

theorem center_sq{N:ℕ}(H:0<N)(v:cartan N):
    lengthSq (traceFree v)=lengthSq v-(∑i,v i)^2/N:=by
  have K:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  let a:ℝ:=(∑i,v i)/N
  have E(i:Fin N):(traceFree v i)^2=(v i)^2-2*a*v i+a^2:=by
    unfold traceFree a;ring
  unfold lengthSq
  simp_rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a
  field_simp [K] <;> ring

theorem center_le_highest{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(K:0<N)(f:Tableau h N):
    lengthSq (traceFree (weight f))≤lengthSq (traceFree (weight (highest h H))):=by
  rw [center_sq K,center_sq K,total_weight,total_weight]
  exact sub_le_sub_right (weight_le_highest H f) _

theorem source_center_actual{N:ℕ}(H:0<N)(v:cartan N)(t:ℝ):
    sourceIntegral (scaled (traceFree v) t)=∫x:cartan N,weylWeight x*exp (t*∑i,v i*traceFree x i) ∂gaussianCartan N:=by
  unfold sourceIntegral
  apply integral_congr_ae
  filter_upwards with x
  unfold sourceWeight
  rw [←exp_sum]
  congr 2
  unfold scaled traceFree
  simp only [mul_sub,sub_mul,sum_sub_distrib,←sum_mul,←mul_sum]
  simp_rw [mul_assoc]
  rw [←mul_sum]
  ring

theorem highest_rows{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(i:Fin N):
    weight (highest h H) i=((univ.filter (fun j:Fin c↦i.val<h j)).card:ℝ):=by
  unfold weight
  simp only [indicator,highest_col]
  rw [←sum_filter]
  simp

theorem strong_U{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N):
    Tendsto (fun t:ℝ↦log (irrepU h N t)/t^2) atTop (𝓝 (lengthSq (weight (highest h H))/2)):=by
  letI:Nonempty (Tableau h N):=⟨highest h H⟩
  have D:0<normFactor h N:=by
    unfold normFactor
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (partition_pos N)
  have A:=finite_slope_normalized (fun f:Tableau h N↦weight f) _ D
  have E: (univ:Finset (Tableau h N)).sup' univ_nonempty (fun f↦lengthSq (weight f)/2)=
      lengthSq (weight (highest h H))/2:=by
    apply le_antisymm
    · apply sup'_le;intro f _;exact div_le_div_of_nonneg_right (weight_le_highest H f) (by norm_num)
    · exact le_sup' (fun f:Tableau h N↦lengthSq (weight f)/2) (mem_univ (highest h H))
  rw [E] at A
  exact A

theorem strong_SU{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(K:0<N):
    Tendsto (fun t:ℝ↦log (irrepSU h N t)/t^2) atTop
      (𝓝 ((lengthSq (weight (highest h H))-(∑j:Fin c,(h j:ℝ))^2/N)/2)):=by
  letI:Nonempty (Tableau h N):=⟨highest h H⟩
  have D:0<normFactor h N:=by
    unfold normFactor
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (partition_pos N)
  have A:=finite_slope_normalized (fun f:Tableau h N↦traceFree (weight f)) _ D
  have E:(univ:Finset (Tableau h N)).sup' univ_nonempty (fun f↦lengthSq (traceFree (weight f))/2)=
      lengthSq (traceFree (weight (highest h H)))/2:=by
    apply le_antisymm
    · apply sup'_le;intro f _;exact div_le_div_of_nonneg_right (center_le_highest H K f) (by norm_num)
    · exact le_sup' (fun f:Tableau h N↦lengthSq (traceFree (weight f))/2) (mem_univ (highest h H))
  rw [E,center_sq K,total_weight] at A
  exact A

def circleIrrepSU{c:ℕ}(h:Fin c→ℕ)(N:ℕ)(lam:ℝ):ℝ:=irrepSU h N (sqrt (lam/(4*N)))

theorem fixed_rank_lambda{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(K:0<N):
    Tendsto (fun lam:ℝ↦log (circleIrrepSU h N lam)/lam) atTop
      (𝓝 ((lengthSq (weight (highest h H))-(∑j:Fin c,(h j:ℝ))^2/N)/(8*N))):=by
  have D:0<(4:ℝ)*N:=by positivity
  have A: Tendsto (fun lam:ℝ↦sqrt (lam/(4*N))) atTop atTop:=
    tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const D)
  have B:=((strong_SU H K).comp A).div_const (4*(N:ℝ))
  convert B.congr' ?_ using 1
  · congr 1;field_simp [D.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam L
    simp only [Function.comp_apply,circleIrrepSU,sq_sqrt (div_nonneg L.le D.le)]
    field_simp [D.ne',L.ne'] <;> ring

#print axioms source_center_actual
#print axioms strong_U
#print axioms fixed_rank_lambda
end AdS5CFT4.Localization.SchurWilsonTableaux
