import AdS5CFT4.Localization.CommutingShellOverlap
/-! # Conditional negative definiteness and finite shell mixtures
A true finite weighted sum of causal profiles is squared and
integrated. Pair renormalization constants cancel for every
finite zero-sum signed coefficient family. This proves the
measured K is conditionally negative definite on logarithmic
radii. Applied to a probability mixture plus a negative unit
at the selected shell, it proves strict global optimality
within arbitrary finite mixtures of uniform positive-radius
shells. No claim over arbitrary angular measures.
-/
open Real Filter Set Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellMixture
open CommutingShellKernel CommutingShellOverlap CommutingShellEnergy

def quad{ι:Type*}[Fintype ι](r w:ι→ℝ):ℝ:=∑i:ι,∑j:ι,w i*w j*K (r i) (r j)
def profiles{ι:Type*}[Fintype ι](r w:ι→ℝ)(s:ℝ):ℝ:=∑i:ι,w i*profile (s-r i)
def renSum{ι:Type*}[Fintype ι](r w:ι→ℝ)(L T:ℝ):ℝ:=∑i:ι,∑j:ι,w i*w j*(overlap L (r i) (r j) T-T)

theorem profile_ct{ι:Type*}[Fintype ι](r:ι→ℝ)(i:ι):Continuous (fun s:ℝ ↦profile (s-r i)):=
  profile_cont.comp (continuous_id.sub continuous_const)
theorem double_constant{ι:Type*}[Fintype ι](w:ι→ℝ)(c:ℝ):
    (∑i:ι,∑j:ι,w i*w j*c)=(∑i:ι,w i)^2*c:=by
  simp_rw [mul_assoc,←mul_sum,←sum_mul,sq];ring
theorem actual_square{ι:Type*}[Fintype ι](r w:ι→ℝ)(L T:ℝ):
    (∫s in L..T,(profiles r w s)^2)=∑i:ι,∑j:ι,w i*w j*overlap L (r i) (r j) T:=by
  have E(s:ℝ):(profiles r w s)^2=∑i:ι,∑j:ι,w i*w j*(profile (s-r i)*profile (s-r j)):=by
    unfold profiles
    rw [sq,sum_mul]
    simp_rw [mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  simp_rw [E]
  have C (i j:ι):Continuous (fun s:ℝ ↦w i*w j*(profile (s-r i)*profile (s-r j))):=
    ((profile_ct r i).mul (profile_ct r j)).const_mul _
  have H(i:ι):IntervalIntegrable (fun s:ℝ ↦∑j:ι,w i*w j*(profile (s-r i)*profile (s-r j))) volume L T:=
    (continuous_finsetSum _ (fun j _ ↦ C i j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦H i)]
  apply sum_congr rfl;intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦(C i j).intervalIntegrable L T)]
  apply sum_congr rfl;intro j _
  rw [intervalIntegral.integral_const_mul,overlap]
theorem ren_square{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=0)(L T:ℝ):
    renSum r w L T=(∫s in L..T,(profiles r w s)^2):=by
  unfold renSum
  simp_rw [mul_sub,sum_sub_distrib]
  rw [double_constant,W,zero_pow (by norm_num:2≠(0:ℕ)),zero_mul,sub_zero,actual_square]
theorem ren_limit{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=0)(L:ℝ)(H:∀i,L≤r i):
    Tendsto (renSum r w L) atTop (𝓝 (-quad r w)):=by
  have E:=tendsto_finsetSum (univ:Finset ι) (fun i _ ↦tendsto_finsetSum (univ:Finset ι)
    (fun j _ ↦(actual_overlap_limit (H i) (H j)).const_mul (w i*w j)))
  have A:(∑i:ι,∑j:ι,w i*w j*(-K (r i) (r j)-3/4))= -quad r w:=by
    unfold quad
    simp_rw [mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib]
    have D:=double_constant w (3/4)
    rw [W,zero_pow (by norm_num:2≠(0:ℕ)),zero_mul] at D
    rw [D,sub_zero]
  rw [A] at E
  exact E
theorem conditional_negative{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=0):quad r w≤0:=by
  let L:ℝ:= -(∑i:ι,|r i|)
  have H(i:ι):L≤r i:=by
    have E:|r i|≤∑j:ι,|r j|:=single_le_sum (fun j _ ↦abs_nonneg (r j)) (mem_univ i)
    exact (neg_le_neg E).trans (neg_abs_le _)
  have E:=ren_limit r w W L H
  have G:∀ᶠT:ℝ in atTop,0≤renSum r w L T:=by
    filter_upwards [eventually_ge_atTop L] with T U
    rw [ren_square r w W]
    exact intervalIntegral.integral_nonneg U (fun _ _ ↦sq_nonneg _)
  have N:=ge_of_tendsto E G
  linarith

def centered{ι:Type*}[Fintype ι](r w:ι→ℝ)(r0:ℝ):ℝ:=
  quad r w-2*(∑i:ι,w i*K (r i) r0)+K r0 r0
theorem centered_nonpos{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=1)(r0:ℝ):
    centered r w r0≤0:=by
  let R:Option ι→ℝ:=fun i ↦i.elim r0 r
  let U:Option ι→ℝ:=fun i ↦i.elim (-1) w
  have H:(∑i:Option ι,U i)=0:=by rw [Fintype.sum_option];simp [U,W]
  have E:=conditional_negative R U H
  have J:quad R U=centered r w r0:=by
    unfold quad centered
    simp only [Fintype.sum_option,U,R,Option.elim_none,Option.elim_some]
    simp only [neg_one_mul,mul_neg,mul_one,neg_mul,neg_neg]
    rw [sum_add_distrib]
    simp_rw [sum_neg_distrib,symmetric r0,quad]
    ring
  rwa [J] at E

def mixtureEnergy{ι:Type*}[Fintype ι](r w:ι→ℝ):ℝ:=
  (∑i:ι,w i*(exp (r i))^2)-quad r w
def selectedLog:ℝ:=log radius
theorem selected_exp:exp selectedLog=radius:=exp_log radius_pos
theorem readout(x:ℝ):radialEnergy radius (exp x)=(exp x)^2-2*K x selectedLog:=by
  unfold radialEnergy
  rw [measured_kernel,selected_exp]
theorem shellEnergy: dilationEnergy radius=radius^2-K selectedLog selectedLog:=by
  unfold dilationEnergy
  rw [measured_kernel,selected_exp,div_self radius_pos.ne'];ring
theorem energy_diff{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=1):
    mixtureEnergy r w-dilationEnergy radius=
    (∑i:ι,w i*(radialEnergy radius (exp (r i))-radialEnergy radius radius))-centered r w selectedLog:=by
  have J:=readout selectedLog
  rw [selected_exp] at J
  unfold mixtureEnergy centered
  rw [shellEnergy]
  simp_rw [readout,J,mul_sub,sum_sub_distrib]
  simp_rw [show ∀i:ι,w i*(2*K (r i) selectedLog)=2*(w i*K (r i) selectedLog) by intro;ring,←mul_sum,←sum_mul,W]
  ring

theorem radialEnergy_le(r:ℝ):radialEnergy radius radius≤radialEnergy radius (exp r):=by
  by_cases H:exp r=radius
  · simp [H]
  · exact (selected_radial_min (exp_pos r).le H).le
theorem finite_mixture_min{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=1)(P:∀i,0≤w i):
    dilationEnergy radius≤mixtureEnergy r w:=by
  have E:=energy_diff r w W
  have G:0≤∑i:ι,w i*(radialEnergy radius (exp (r i))-radialEnergy radius radius):=
    sum_nonneg (fun i _ ↦mul_nonneg (P i) (sub_nonneg.mpr (radialEnergy_le (r i))))
  have H:=centered_nonpos r w W selectedLog
  linarith
theorem strict_mixture{ι:Type*}[Fintype ι](r w:ι→ℝ)(W:∑i:ι,w i=1)(P:∀i,0≤w i)
    (H:∃i,0<w i∧exp (r i)≠radius):dilationEnergy radius<mixtureEnergy r w:=by
  obtain ⟨i,I,N⟩:=H
  have G:0<w i*(radialEnergy radius (exp (r i))-radialEnergy radius radius):=
    mul_pos I (sub_pos.mpr (selected_radial_min (exp_pos _).le N))
  have E:=G.trans_le (single_le_sum (f:=fun i ↦w i*(radialEnergy radius (exp (r i))-radialEnergy radius radius))
    (fun j _ ↦mul_nonneg (P j) (sub_nonneg.mpr (radialEnergy_le (r j)))) (mem_univ i))
  have F:=energy_diff r w W
  have J:=centered_nonpos r w W selectedLog
  linarith

#print axioms actual_square
#print axioms conditional_negative
#print axioms centered_nonpos
#print axioms finite_mixture_min
#print axioms strict_mixture
end AdS5CFT4.Localization.CommutingShellMixture
