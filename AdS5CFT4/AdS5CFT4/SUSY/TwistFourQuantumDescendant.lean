import AdS5CFT4.SUSY.TwistFourQuantumBlock

/-! # Subleading fixed-V contribution of all twist-four descendants
Use b=zbar and x=1−V/(1−b); then U=b x and (1−x)(1−b)=V exactly.
Take the true first right derivative after summing the full
Dolan–Osborn determinant. The crossed low seed contributes already at
this order and cannot be dropped at spin zero. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedDesc
open OneLoopLC

def X (V b:ℝ):=1-V/(1-b)
def base (x:ℝ):=obs (1-x)
def aux (V b:ℝ):=X V b*base (X V b)*f b/(X V b-b)
def shift (V:ℝ):= -V/(1-V)*deriv base (1-V)+
    (1/(1-V)^2+3/(2*(1-V)))*obs V-(1/5:ℝ)*f (1-V)/(1-V)^2

theorem fixedV (V:ℝ){b:ℝ}(h:b≠1):(1-X V b)*(1-b)=V:=by
  unfold X;field_simp [sub_ne_zero.mpr h.symm];ring

theorem xjet (V:ℝ):HasDerivAt (X V) (-V) 0:=by
  apply (((hasDerivAt_const 0 V).div ((hasDerivAt_id (0:ℝ)).const_sub 1) (by norm_num)).const_sub 1).congr_deriv
  simp

theorem base_jet {V:ℝ}(v:0<V)(h:V<1):HasDerivAt base (deriv base (1-V)) (1-V):=by
  apply DifferentiableAt.hasDerivAt
  unfold base obs;fun_prop (disch:=first | simp only [sub_sub_cancel];positivity [sub_pos.mpr h] | linarith)

theorem auxjet {V:ℝ}(v:0<V)(h:V<1):HasDerivAt (aux V)
    (-V*deriv base (1-V)+(3/2+1/(1-V))*obs V) 0:=by
  let z:=1-V
  have I:X V 0=z:=by simp [X,z]
  have B:base z=obs V:=by simp [base,z]
  have d:=xjet V
  have H:HasDerivAt (fun b↦base (X V b)) (deriv base z*(-V)) 0:=by
    have J:HasDerivAt base (deriv base z) (X V 0):=by rw [I];exact base_jet v h
    exact J.comp 0 d
  apply ((((d.mul H).mul fd₀).div (d.sub (hasDerivAt_id 0)) (by change X V 0-0≠0;rw [I,sub_zero];exact (sub_pos.mpr h).ne'))).congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,I,B,f₀,id_eq,sub_zero,mul_one]
  change _= -V*deriv base z+(3/2+1/z)*obs V
  field_simp [(sub_pos.mpr h).ne',show z≠0 from (sub_pos.mpr h).ne'];ring

theorem range' {V:ℝ}(v:0<V)(h:V<1):∀ᶠ b:ℝ in 𝓝[>] 0,0<X V b ∧ X V b<1 ∧ b<X V b:=by
  have T:Tendsto (X V) (𝓝[>] 0) (𝓝 (1-V)):=by
    simpa [X] using ((xjet V).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  have B:Tendsto (fun b:ℝ↦b) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  filter_upwards [T.eventually (lt_mem_nhds (sub_pos.mpr h)),T.eventually (gt_mem_nhds (by linarith:1-V<1)),B.eventually_lt T (sub_pos.mpr h)] with b a c k;exact ⟨a,c,k⟩

theorem descendants {V:ℝ}(v:0<V)(h:V<1):
    Tendsto (fun b↦((∑'i,full (X V b) b i)-obs V)/(b*X V b))
      (𝓝[>] 0) (𝓝 (shift V)):=by
  let z:=1-V
  have Z:0<z:=sub_pos.mpr h
  have Z1:z<1:=by dsimp [z];linarith
  have I:X V 0=z:=by simp [X,z]
  have A:aux V 0=obs V:=by unfold aux;rw [I,f₀];simp only [sub_zero,mul_one,base];unfold z;rw [sub_sub_cancel];field_simp [Z.ne']
  have T:Tendsto (X V) (𝓝[>] 0) (𝓝 z):=by rw [←I];exact (xjet V).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun b:ℝ↦b) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have D:Tendsto (fun b↦X V b-b) (𝓝[>] 0) (𝓝 z):=by simpa using T.sub B
  have F:=(fcont Z.le Z1).tendsto.comp T
  have G:=((auxjet v h).tendsto_slope_zero_right.div T Z.ne').sub ((c_edge.mul F).div (T.mul D) (mul_ne_zero Z.ne' Z.ne'))
  have R:((-V*deriv base z+(3/2+1/z)*obs V)/z-1/5*f z/(z*z))=shift V:=by unfold shift z;field_simp [(sub_pos.mpr h).ne'];ring
  rw [←R];apply G.congr'
  filter_upwards [range' v h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with b R P
  change 0<b at P
  obtain ⟨x,x1,bx⟩:=R
  have E:c (X V b)=base (X V b):=summed (by linarith) (by linarith)
  rw [(total x x1 P (bx.trans x1)).tsum_eq]
  simp only [Pi.div_apply,zero_add,smul_eq_mul,Function.comp_def]
  rw [A];simp only [det,E,aux]
  field_simp [P.ne',x.ne',(sub_pos.mpr bx).ne'];ring

#print axioms descendants
end AdS5CFT4.SUSY.MixedDesc
