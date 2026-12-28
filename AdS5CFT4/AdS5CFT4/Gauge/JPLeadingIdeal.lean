import AdS5CFT4.Gauge.JPLeadingInvariant
/-! Leading curvature invariant on the physical branch at s = 4/3. -/
noncomputable section
namespace AdS5CFT4.Gauge.JP
open Real Filter Set Finset
open scoped BigOperators Topology
theorem ideal_delta:delta (4/3)=1/3:=by unfold delta;norm_num
theorem ideal_w(i:Fin 4):w (4/3) i= ![-6,2,2,2] i:=by
  fin_cases i <;>norm_num [w,b,ideal_delta]
def kt(x:ℝ):ℝ:= -(x^2-10*x+1)/(1+x)^2
def km(x:ℝ):ℝ:= -(x^2+6*x+1)/(1+x)^2
def ks(x:ℝ):ℝ:= -(x-1)^2/(1+x)^2
theorem ideal_radial_time {x:ℝ}(xp:0<x)(x1:x<1):
    sectionK (H (4/3) x) (DH (4/3) x) none (some 0)=kt x:=by
  unfold sectionK AdS5CFT4.Localization.BlackStringCartan.sectionK H DH kt
  rw [ideal_w]
  norm_num
  field_simp [show 1-x^2≠0 by nlinarith,show 1+x≠0 by linarith]
  ring
theorem ideal_radial_space {x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4)(in0:i≠0):
    sectionK (H (4/3) x) (DH (4/3) x) none (some i)=km x:=by
  have W:w (4/3) i=2:=by fin_cases i <;>simp_all [ideal_w]
  unfold sectionK AdS5CFT4.Localization.BlackStringCartan.sectionK H DH km
  rw [W]
  field_simp [show 1-x^2≠0 by nlinarith,show 1+x≠0 by linarith]
  ring
theorem ideal_time_space {x:ℝ}(xp:0<x)(x1:x<1)(i:Fin 4)(in0:i≠0):
    sectionK (H (4/3) x) (DH (4/3) x) (some 0) (some i)=km x:=by
  have W:w (4/3) i=2:=by fin_cases i <;>simp_all [ideal_w]
  unfold sectionK AdS5CFT4.Localization.BlackStringCartan.sectionK H km
  rw [if_neg (Ne.symm in0),W,ideal_w]
  norm_num
  field_simp [show 1-x^2≠0 by nlinarith,show 1+x≠0 by linarith]
  ring
theorem ideal_space_space {x:ℝ}(xp:0<x)(x1:x<1)(i j:Fin 4)(in0:i≠0)(jn0:j≠0)(hn:i≠j):
    sectionK (H (4/3) x) (DH (4/3) x) (some i) (some j)=ks x:=by
  have W:w (4/3) i=2:=by fin_cases i <;>simp_all [ideal_w]
  have V:w (4/3) j=2:=by fin_cases j <;>simp_all [ideal_w]
  unfold sectionK AdS5CFT4.Localization.BlackStringCartan.sectionK H ks
  rw [if_neg hn,W,V]
  field_simp [show 1-x^2≠0 by nlinarith,show 1+x≠0 by linarith]
  ring
theorem section_symmetric(q dq:Rates)(i j:I):sectionK q dq i j=sectionK q dq j i:=by
  cases i <;>cases j <;>simp [sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK,eq_comm,mul_comm]
theorem ideal_all_sections {x:ℝ}(xp:0<x)(x1:x<1)(i j:I):
    sectionK (H (4/3) x) (DH (4/3) x) i j=
      if i=j then 0 else if (i=none ∧ j=some 0)∨(i=some 0 ∧ j=none) then kt x
      else if i=none∨i=some 0∨j=none∨j=some 0 then km x else ks x:=by
  cases i with
  | none=>
    cases j with
    | none=>simp [sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK]
    | some j=>
      by_cases H:j=0
      · subst j;simpa using ideal_radial_time xp x1
      · simpa [H] using ideal_radial_space xp x1 j H
  | some i=>
    cases j with
    | none=>
      rw [section_symmetric]
      by_cases H:i=0
      · subst i;simpa using ideal_radial_time xp x1
      · simpa [H] using ideal_radial_space xp x1 i H
    | some j=>
      by_cases E:i=j
      · subst j;simp [sectionK,AdS5CFT4.Localization.BlackStringCartan.sectionK]
      · by_cases I0:i=0
        · subst i;simpa [E,Ne.symm E] using ideal_time_space xp x1 j (Ne.symm E)
        · by_cases J0:j=0
          · subst j;rw [section_symmetric];simpa [E,I0] using ideal_time_space xp x1 i I0
          · simpa [E,I0,J0] using ideal_space_space xp x1 i j I0 J0 E
theorem ideal_invariant_exact {x:ℝ}(xp:0<x)(x1:x<1):
    physicalInvariant (4/3) x=40+1152*x^2/(1+x)^4:=by
  rw [physical_squares xp x1]
  simp_rw [ideal_all_sections xp x1]
  norm_num [Fintype.sum_option,Fin.sum_univ_succ]
  unfold kt km ks
  field_simp [show 1+x≠0 by linarith]
  ring
theorem ideal_horizon_finite:Tendsto (physicalInvariant (4/3)) (𝓝[<] (1:ℝ)) (𝓝 112):=by
  have C:ContinuousAt (fun x:ℝ=>40+1152*x^2/(1+x)^4) 1:=by fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  norm_num at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  exact (ideal_invariant_exact hx.1 hx.2).symm
#print axioms ideal_invariant_exact
#print axioms ideal_horizon_finite
end AdS5CFT4.Gauge.JP
