import AdS5CFT4.Moduli.STUThermoHessian
/-! The reduced thermodynamic variables used in the true Hessian are
not unconstrained formal coordinates. Recover an actual positive STU
horizon and nonnegative geometric charge parameters for every positive
entropy and nonnegative independent reduced charges. Positive
temperature then ensures the same horizon is outermost in r>h. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real
theorem energy_pos(s:ℝ)(j:Charge):0<energy0 s j:=exp_pos _
theorem energy_cube {s:ℝ}(sp:0<s)(j:Charge):
    energy0 s j^3=(s^2+j 0^2)*(s^2+j 1^2)*(s^2+j 2^2)/s^2:=by
  unfold energy0
  rw [←exp_nat_mul]
  norm_num
  rw [show 3*((log (s^2+j 0^2)+log (s^2+j 1^2)+log (s^2+j 2^2)-2*log s)/3)=
    log (s^2+j 0^2)+log (s^2+j 1^2)+log (s^2+j 2^2)-2*log s by ring,
    exp_sub,exp_add,exp_add,exp_log (by positivity :0<s^2+j 0^2),exp_log (by positivity :0<s^2+j 1^2),
    exp_log (by positivity :0<s^2+j 2^2),two_mul,exp_add,exp_log sp,pow_two]
def backH(s:ℝ)(j:Charge):ℝ:=s/sqrt (energy0 s j)
def backQ(s:ℝ)(j:Charge):Charge:=fun i=>j i^2/energy0 s j
theorem backH_pos {s:ℝ}(sp:0<s)(j:Charge):0<backH s j:=by unfold backH;positivity [energy_pos s j]
theorem backQ_nonneg(s:ℝ)(j:Charge)(i:Fin 3):0≤backQ s j i:=by unfold backQ;positivity [energy_pos s j]
theorem backH_square(s:ℝ)(j:Charge):backH s j^2=s^2/energy0 s j:=by
  unfold backH;rw [div_pow,sq_sqrt (energy_pos s j).le]
theorem backB(s:ℝ)(j:Charge)(i:Fin 3):
    B (backQ s j) (backH s j) i=(s^2+j i^2)/energy0 s j:=by
  unfold B backQ
  rw [backH_square,add_div]
theorem backP {s:ℝ}(sp:0<s)(j:Charge):
    P (backQ s j) (backH s j)=s^2:=by
  unfold P
  rw [backB,backB,backB]
  have mp:=energy_pos s j
  have e:=energy_cube sp j
  field_simp [sp.ne'] at e
  field_simp [mp.ne']
  linear_combination -e
theorem actual_back {s:ℝ}(sp:0<s)(j:Charge)(jp:∀i,0≤j i):
    horizonM (backQ s j) (backH s j)=energy0 s j ∧
    entropy0 (backQ s j) (backH s j)=s ∧
    ∀i:Fin 3,j0 (backQ s j) (backH s j) i=j i:=by
  have mp:=energy_pos s j
  have hm:horizonM (backQ s j) (backH s j)=energy0 s j:=by
    unfold horizonM;rw [backP sp,backH_square]
    field_simp [sp.ne',mp.ne'] <;>ring
  refine ⟨hm,?_,?_⟩
  · unfold entropy0;rw [backP sp,sqrt_sq sp.le]
  · intro i
    unfold j0
    rw [hm]
    have e:energy0 s j*backQ s j i=j i^2:=by unfold backQ;field_simp [mp.ne']
    rw [e,sqrt_sq (jp i)]
theorem P_times_c {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    P Q h*c Q h=B Q h 0*B Q h 1+B Q h 0*B Q h 2+B Q h 1*B Q h 2:=by
  unfold P c w
  field_simp [(Bpos hp qp 0).ne',(Bpos hp qp 1).ne',(Bpos hp qp 2).ne'] <;>ring
theorem exterior_factor (Q:Charge)(M h r:ℝ):
    D Q M r-D Q M h=(r^2-h^2)*
      (B Q h 0*B Q h 1+B Q h 0*B Q h 2+B Q h 1*B Q h 2-M+
        (r^2-h^2)*bsum Q h+(r^2-h^2)^2):=by
  unfold D P bsum B;ring
theorem positiveTemp_outer {Q:Charge}{L h r:ℝ}(hp:0<h)(lp:0<L)(qp:∀i,0≤Q i)
    (tp:0<Temp Q L h)(hr:h<r):0<D Q (horizonM Q h) r:=by
  have ep:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have kpos:0<P Q h*c Q h-horizonM Q h:=by
    unfold Temp at tp
    exact (div_pos_iff_of_pos_right (by positivity :0<2*π*L^2*entropy0 Q h)).mp tp
  rw [P_times_c hp qp] at kpos
  have t:0<r^2-h^2:=sub_pos.mpr ((sq_lt_sq₀ hp.le (hp.trans hr).le).mpr hr)
  have p:0<bsum Q h:=by unfold bsum;positivity [Bpos hp qp 0,Bpos hp qp 1,Bpos hp qp 2]
  have eq:=exterior_factor Q (horizonM Q h) h r
  rw [horizon_zero hp,sub_zero] at eq
  rw [eq]
  exact mul_pos t (add_pos (add_pos kpos (mul_pos t p)) (sq_pos_of_pos t))
#print axioms energy_cube
#print axioms actual_back
#print axioms positiveTemp_outer
end AdS5CFT4.Moduli.STU
