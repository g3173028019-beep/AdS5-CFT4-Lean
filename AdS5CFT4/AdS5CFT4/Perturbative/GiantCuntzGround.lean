import AdS5CFT4.Perturbative.GiantCuntzForm

/-! Exact normalized coherent ground state of the
collective-coordinate open Cuntz Hamiltonian at one
loop. Both endpoints are strictly inside the disk,
so the entire interpolated coherent state is genuinely
square summable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Finset

def point(ξ η:ℂ)(r:ℝ):ℂ:=((1-r:ℝ):ℂ)*ξ+(r:ℂ)*η
def line(ξ η:ℂ)(k j:ℕ):ℂ:=point ξ η ((j:ℝ)/(k+1))
def coords(ξ η:ℂ)(k:ℕ)(i:Fin k):ℂ:=line ξ η k (i.val+1)
def groundState(ξ η:ℂ)(k:ℕ):State k:=coherent (coords ξ η k)

theorem point_inside {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1){r:ℝ}(R:0≤r)(S:r≤1):
    ‖point ξ η r‖<1:=by
  unfold point
  calc
    _≤‖((1-r:ℝ):ℂ)*ξ‖+‖(r:ℂ)*η‖:=norm_add_le _ _
    _=(1-r)*‖ξ‖+r*‖η‖:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr S),abs_of_nonneg R]
    _<1:=by
      by_cases H:r=0
      · simp [H,X]
      · have T:0<r:=lt_of_le_of_ne R (Ne.symm H)
        have A:=mul_le_mul_of_nonneg_left X.le (sub_nonneg.mpr S)
        have B:=mul_lt_mul_of_pos_left Y T
        nlinarith

theorem coords_inside {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(i:Fin k):
    ‖coords ξ η k i‖<1:=by
  unfold coords line
  push_cast
  exact point_inside X Y (by positivity) ((div_le_one (by positivity : 0<(k:ℝ)+1)).2
    (by exact_mod_cast (show i.val+1≤k+1 by omega)))

theorem exact_ground_norm {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ):
    HasSum (fun n:Config k=>‖groundState ξ η k n‖^2) 1:=
  normalized_coherent k (coords ξ η k) (coords_inside X Y k)

theorem line_zero(ξ η:ℂ)(k:ℕ):line ξ η k 0=ξ:=by simp [line,point]
theorem line_last(ξ η:ℂ)(k:ℕ):line ξ η k (k+1)=η:=by
  unfold line;push_cast
  rw [div_self (by positivity : (k:ℝ)+1≠0)]
  simp [point]

theorem line_edge(ξ η:ℂ)(k j:ℕ):
    line ξ η k (j+1)-line ξ η k j=(η-ξ)/((k:ℂ)+1):=by
  unfold line point;push_cast
  field_simp [show (k:ℂ)+1≠0 by exact_mod_cast (show k+1≠0 by omega)] <;>ring

theorem actual_site_coherent(ξ η:ℂ)(k j:ℕ)(n:Config k)(J:j≤k+1):
    site ξ η j (groundState ξ η k) n=line ξ η k j*groundState ξ η k n:=by
  by_cases H:j=0
  · subst j; simp [site,line_zero]
  · by_cases Q:j≤k
    · simp only [site,dif_neg H,dif_pos Q,groundState,actual_coherent_shift]
      have E:(⟨j-1,by omega⟩:Fin k).val+1=j:=by change j-1+1=j;omega
      simp only [coords,E]
    · have E:j=k+1:=by omega
      subst j
      simp [site,line_last]

theorem actual_edge_coherent(ξ η:ℂ)(k j:ℕ)(n:Config k)(J:j<k+1):
    edge ξ η (groundState ξ η k) j n=
      ((η-ξ)/((k:ℂ)+1))*groundState ξ η k n:=by
  unfold edge
  rw [actual_site_coherent ξ η k (j+1) n (by omega),
    actual_site_coherent ξ η k j n (by omega),←sub_mul,line_edge]

theorem exact_ground_energy {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ):
    form ξ η (groundState ξ η k)=‖η-ξ‖^2/((k:ℝ)+1):=by
  unfold form
  have E(n:Config k):∑j∈range (k+1),‖edge ξ η (groundState ξ η k) j n‖^2=
      (‖η-ξ‖^2/((k:ℝ)+1))*‖groundState ξ η k n‖^2:=by
    have H:∀j∈range (k+1),‖edge ξ η (groundState ξ η k) j n‖^2=
        ‖(η-ξ)/((k:ℂ)+1)‖^2*‖groundState ξ η k n‖^2:=by
      intro j J
      rw [actual_edge_coherent ξ η k j n (mem_range.mp J),norm_mul,mul_pow]
    rw [sum_congr rfl H,sum_const,card_range,nsmul_eq_mul,norm_div,div_pow]
    have R:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [R];push_cast
    field_simp [show (k:ℝ)+1≠0 by positivity] <;>ring
  simp_rw [E]
  rw [tsum_mul_left,(exact_ground_norm X Y k).tsum_eq,mul_one]

theorem global_ground {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(ψ:State k)
    (H:HasSum (fun n=>‖ψ n‖^2) 1):
    form ξ η (groundState ξ η k)≤form ξ η ψ:=by
  rw [exact_ground_energy X Y k]
  have G:=global_form_lower ξ η ψ H.summable
  unfold normSquare at G
  rw [H.tsum_eq,mul_one] at G
  simpa only [Nat.cast_succ] using G

def oneLoop(lam:ℝ){k:ℕ}(ξ η:ℂ)(ψ:State k):ℝ:=lam/(8*Real.pi^2)*form ξ η ψ

theorem ground_one_loop {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(lam:ℝ):
    oneLoop lam ξ η (groundState ξ η k)=lam*‖η-ξ‖^2/(8*Real.pi^2*((k:ℝ)+1)):=by
  unfold oneLoop;rw [exact_ground_energy X Y k];field_simp [Real.pi_ne_zero,show (k:ℝ)+1≠0 by positivity] <;>ring

#print axioms exact_ground_energy
#print axioms global_ground
#print axioms ground_one_loop
end AdS5CFT4.Perturbative.GiantCuntz
