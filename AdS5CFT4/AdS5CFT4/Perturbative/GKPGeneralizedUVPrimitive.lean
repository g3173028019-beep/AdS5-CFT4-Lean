import AdS5CFT4.Perturbative.GKPGeneralizedPrimitives
/-! Controlled ultraviolet limit of the actual common-cutoff
primitive. The large p² and log p terms cancel analytically,
without subtracting distinct divergent infinite integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Generalized
open Real Filter
open scoped Topology

def rootRatio(m p:ℝ):ℝ:=√(1+m/p^2)

theorem rootRatio_limit(m:ℝ):Tendsto (rootRatio m) atTop (𝓝 1):=by
  have H:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul m
  have J: Tendsto (fun p:ℝ=>m/p^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using H
  have K:=(J.const_add 1).sqrt
  unfold rootRatio
  simpa using K

theorem rootRatio_eq(m p:ℝ)(M:0<m)(P:0<p):
    massRoot m p=p*rootRatio m p:=by
  have A:0≤massRoot m p:=(massRoot_pos m p M).le
  have B:0≤p*rootRatio m p:=mul_nonneg P.le (sqrt_nonneg _)
  have H:(massRoot m p)^2=(p*rootRatio m p)^2:=by
    rw [massRoot_sq m p M,mul_pow,rootRatio,sq_sqrt (by positivity)]
    field_simp [P.ne']
  exact le_antisymm ((sq_le_sq₀ A B).mp H.le) ((sq_le_sq₀ B A).mp H.ge)

theorem rootShift_eq(m p:ℝ)(M:0<m)(P:0<p):
    p*(massRoot m p-p)=m/(rootRatio m p+1):=by
  have H:0<rootRatio m p+1:=by unfold rootRatio;positivity
  apply (eq_div_iff H.ne').mpr
  rw [rootRatio_eq m p M P]
  calc
    _=p^2*((rootRatio m p)^2-1):=by ring
    _=m:=by rw [rootRatio,sq_sqrt (by positivity)];field_simp [P.ne'] <;> ring

theorem rootShift_limit(m:ℝ)(M:0<m):
    Tendsto (fun p:ℝ=>p*(massRoot m p-p)) atTop (𝓝 (m/2)):=by
  have L:=(tendsto_const_nhds (x:=m)).div ((rootRatio_limit m).add_const 1) (by norm_num)
  rw [show (1:ℝ)+1=2 by norm_num] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  exact (rootShift_eq m p M hp).symm

def ordinaryTail(m p:ℝ):ℝ:=ordinaryPrim m p-p^2/2-m/2*log (2*p)

theorem ordinaryTail_eq(m p:ℝ)(M:0<m)(P:0<p):
    ordinaryTail m p=(p*(massRoot m p-p)+m*log ((1+rootRatio m p)/2))/2:=by
  have E:p+massRoot m p=2*p*((1+rootRatio m p)/2):=by rw [rootRatio_eq m p M P];ring
  unfold ordinaryTail ordinaryPrim
  rw [E,log_mul (by positivity:2*p≠0) (by unfold rootRatio;positivity)]
  ring

theorem ordinaryTail_limit(m:ℝ)(M:0<m):Tendsto (ordinaryTail m) atTop (𝓝 (m/4)):=by
  have L:(Tendsto (fun p:ℝ=>(1+rootRatio m p)/2) atTop (𝓝 1)):=by
    simpa using ((rootRatio_limit m).const_add 1).div_const 2
  have G:=L.log (by norm_num)
  have H:=((rootShift_limit m M).add (G.const_mul m)).div_const 2
  simp only [log_one,mul_zero,add_zero] at H
  rw [show (m/2)/2=m/4 by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p P
  exact (ordinaryTail_eq m p M P).symm

theorem mixedX_atTop(u:ℝ)(U:u^2<1):Tendsto (mixedX u) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max b 0)] with p hp
  have P:0≤p:=le_trans (le_max_right _ _) hp
  have H: b≤p:=le_trans (le_max_left _ _) hp
  unfold mixedX rad
  linarith [sqrt_nonneg (p^2+4-4*u^2)]

theorem mixedX_ratio_limit(u:ℝ)(U:u^2<1):
    Tendsto (fun p=>mixedX u p/p) atTop (𝓝 2):=by
  have M:0<massA u:=by unfold massA;linarith
  have L:=(rootRatio_limit (massA u)).const_add 1
  rw [show (1:ℝ)+1=2 by norm_num] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p P
  unfold mixedX
  rw [rad_mass_eq,rootRatio_eq _ p M P]
  field_simp [P.ne']

theorem mixedX_shift_limit(u:ℝ)(U:u^2<1):
    Tendsto (fun p=>mixedX u p^2-4*p^2) atTop (𝓝 (2*massA u)):=by
  have M:0<massA u:=by unfold massA;linarith
  have L:=(rootShift_limit (massA u) M).mul ((rootRatio_limit (massA u)).const_add 3)
  rw [show (massA u/2)*(3+1)=2*massA u by ring] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p P
  unfold mixedX
  rw [rad_mass_eq,rootRatio_eq _ p M P]
  ring

def mixedTail(u p:ℝ):ℝ:=mixedPrim u p-p^2-(2-u^2)*log (4*p)

theorem mixedTail_eq(u p:ℝ)(P:0<p)(U:0<u)(V:u<1):
    mixedTail u p=((mixedX u p)^2-4*p^2+mixedX u p*
      (massRoot (massB u) (mixedX u p)-mixedX u p))/4-
      massA u/2*rootRatio (massB u) (mixedX u p)+
      (2-u^2)*log ((mixedX u p/p)*(1+rootRatio (massB u) (mixedX u p))/4):=by
  have V2:u^2<1:=by nlinarith
  have A:0<massA u:=by unfold massA;linarith
  have B:0<massB u:=by unfold massB;positivity
  have X:=mixedX_pos u p P.le V2
  have E:mixedX u p+massRoot (massB u) (mixedX u p)=
      (4*p)*((mixedX u p/p)*(1+rootRatio (massB u) (mixedX u p))/4):=by
    rw [rootRatio_eq (massB u) _ B X]
    field_simp [P.ne'] <;> ring
  unfold mixedTail mixedPrim mixedPrimX
  rw [E,log_mul (by positivity:4*p≠0) (by unfold rootRatio;positivity),
    show massB u/4+massA u/2=2-u^2 by unfold massA massB;ring]
  have F:massRoot (massB u) (mixedX u p)/mixedX u p=rootRatio (massB u) (mixedX u p):=by
    rw [rootRatio_eq (massB u) _ B X]
    field_simp [X.ne']
  rw [F]
  ring

theorem mixedTail_limit(u:ℝ)(U:0<u)(V:u<1):Tendsto (mixedTail u) atTop (𝓝 (u^2/2)):=by
  have V2:u^2<1:=by nlinarith
  have B:0<massB u:=by unfold massB;positivity
  have X:=mixedX_atTop u V2
  have L:=mixedX_shift_limit u V2
  have R:=(rootShift_limit (massB u) B).comp X
  have C:=(rootRatio_limit (massB u)).comp X
  have J:=( (mixedX_ratio_limit u V2).mul (C.const_add 1)).div_const 4
  have K:Tendsto (fun p=>(mixedX u p/p)*(1+rootRatio (massB u) (mixedX u p))/4)
      atTop (𝓝 1):=by norm_num [Function.comp_def] at J ⊢; exact J
  have Log:=K.log (by norm_num)
  have H:=(((L.add R).div_const 4).sub (C.const_mul (massA u/2))).add (Log.const_mul (2-u^2))
  have E:((2*massA u+massB u/2)/4-massA u/2*1)+(2-u^2)*log 1=u^2/2:=by
    rw [log_one];unfold massA massB;ring
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p P
  exact (mixedTail_eq u p P U V).symm

#print axioms ordinaryTail_limit
#print axioms mixedTail_limit
end AdS5CFT4.Perturbative.GKP.Generalized
