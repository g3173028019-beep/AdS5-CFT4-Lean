import AdS5CFT4.Protected.MixedProcaExchangeForm
/-! The inverse field of the general charged scalar current is
verified with the actual exterior derivative and all five terms
of the covariant Proca divergence. The p=2 case is the existing
massless Maxwell solution; no general Green uniqueness is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed
open Real Filter
open scoped Topology
lemma biv_deriv{x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (biv a b) x k i j=
 (v x a k*v x a i-del k i)*v x b j+v x a i*(v x b k*v x b j-del k j)-
 (v x b k*v x b i-del k i)*v x a j-v x b i*(v x a k*v x a j-del k j):=by
 have A:=fun l=>vD hz ha k l
 have B:=fun l=>vD hz hb k l
 have Da:=busemann_hess hz ha k i
 have Db:=busemann_hess hz hb k j
 have Dc:=busemann_hess hz hb k i
 have Dd:=busemann_hess hz ha k j
 unfold dcov dir at Da Db Dc Dd
 rw [(A i).deriv] at Da
 rw [(B j).deriv] at Db
 rw [(B i).deriv] at Dc
 rw [(A j).deriv] at Dd
 unfold d2 dir biv
 have D:=(((A i).mul (B j)).sub ((B i).mul (A j))).deriv
 change deriv (fun t=>v (seg x k t) a i*v (seg x k t) b j-v (seg x k t) b i*v (seg x k t) a j) 0=_ at D
 rw [D]
 simp only [seg0]
 linear_combination v x b j*Da+v x a i*Db-v x a j*Dc-v x b i*Dd
lemma trace_biv{x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(j:I):
 divergence (biv a b) x j=(inner5 (v x a) (v x b)-3)*(v x b j-v x a j):=by
 unfold divergence
 simp_rw [biv_deriv hz ha hb,del_self]
 have H(k:I):
  (v x a k*v x a k-1)*v x b j+v x a k*(v x b k*v x b j-del k j)-
  (v x b k*v x b k-1)*v x a j-v x b k*(v x a k*v x a j-del k j)=
   v x a k*v x b k*(v x b j-v x a j)-(v x b j-v x a j)+
   v x a k*v x a k*v x b j-v x b k*v x b k*v x a j+del k j*(v x b k-v x a k):=by ring
 simp_rw [H]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
 simp only [←Finset.sum_mul]
 have D:(∑ k:I,del k j*(v x b k-v x a k))=v x b j-v x a j:=by simp [del]
 have Eab:(∑ k:I,v x a k*v x b k)=inner5 (v x a) (v x b):=rfl
 have Eaa:(∑ k:I,v x a k*v x a k)=inner5 (v x a) (v x a):=rfl
 have Ebb:(∑ k:I,v x b k*v x b k)=inner5 (v x b) (v x b):=rfl
 rw [D,Eab,Eaa,Ebb,gradient_unit hz ha,gradient_unit hz hb]
 norm_num;ring
lemma log_contract(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(j:I):
 (∑ k:I,logarithmic n a b x k*biv a b x k j)=
 (1+((n:ℝ)+1)*inner5 (v x a) (v x b))*v x b j-
 (inner5 (v x a) (v x b)+(n:ℝ)+1)*v x a j:=by
 have E(k:I):logarithmic n a b x k*biv a b x k j=
  (v x a k*v x a k+((n:ℝ)+1)*(v x a k*v x b k))*v x b j-
  (v x a k*v x b k+((n:ℝ)+1)*(v x b k*v x b k))*v x a j:=by
   unfold logarithmic biv;push_cast;ring
 simp_rw [E,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum]
 change (inner5 (v x a) (v x a)+((n:ℝ)+1)*inner5 (v x a) (v x b))*v x b j-
   (inner5 (v x a) (v x b)+((n:ℝ)+1)*inner5 (v x b) (v x b))*v x a j=_
 rw [gradient_unit hz ha,gradient_unit hz hb];ring
lemma cov_strength(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(k i j:I):
 d2 (strength n a b) x k i j= -(weight n a b x/(2*Q a b))*
 (logarithmic n a b x k*biv a b x i j+d2 (biv a b) x k i j):=by
 have A:=fun l=>vD hz ha k l
 have B:=fun l=>vD hz hb k l
 have BV:=((A i).mul (B j)).sub ((B i).mul (A j))
 have W:=weight_deriv n hz ha hb k
 have D:=((W.mul BV).neg.div_const (2*Q a b)).deriv
 simp only [d2,dir,strength,biv,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply] at D ⊢
 have H:=BV.deriv
 change deriv (fun t=>v (seg x k t) a i*v (seg x k t) b j-v (seg x k t) b i*v (seg x k t) a j) 0=_ at H
 rw [D,H]
 simp only [seg0]
 field_simp [hz.ne',hQ] <;>ring
lemma genuine_curlD(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(k i j:I):
 d2 (exterior (potential n a b)) x k i j=d2 (strength n a b) x k i j:=by
 have E:∀ᶠ t:ℝ in 𝓝 0,0<seg x k t 0:=(pD x k 0).continuousAt.eventually (by simpa using lt_mem_nhds hz)
 have F:(fun t=>exterior (potential n a b) (seg x k t) i j)=ᶠ[𝓝 0]
  fun t=>strength n a b (seg x k t) i j:=E.mono fun t ht=>actual_curl n ht ha hb hQ i j
 unfold d2 dir;rw [F.deriv_eq];simp_rw [actual_curl n hz ha hb hQ]
lemma div_strength(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(j:I):
 divergence (exterior (potential n a b)) x j=-(weight n a b x/(2*Q a b))*
 (((n:ℝ)+2)*inner5 (v x a) (v x b)-2)*v x b j+
 (weight n a b x/(2*Q a b))*(2*inner5 (v x a) (v x b)+(n:ℝ)-2)*v x a j:=by
 unfold divergence
 simp_rw [genuine_curlD n hz ha hb hQ,cov_strength n hz ha hb hQ,←Finset.mul_sum,Finset.sum_add_distrib]
 rw [log_contract n hz ha hb]
 change -(weight n a b x/(2*Q a b))*(_+divergence (biv a b) x j)=_
 rw [trace_biv hz ha hb];ring
/-- Genuine mixed Proca source equation for p=n+2 positive integer.
The mass is p(p−2). The result uses the actual Poincaré derivative,
not a polynomial proposed in Mellin variables. -/
theorem sourced_Proca(n:ℕ){x a b:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hQ:Q a b≠0)(j:I):
 -divergence (exterior (potential n a b)) x j+(n:ℝ)*((n:ℝ)+2)*potential n a b x j=current n a b x j:=by
 rw [div_strength n hz ha hb hQ j,current_read n hz ha hb j,gradient_dot hz ha hb]
 unfold potential weight diffV
 have hp:((n:ℝ)+2)≠0:=by positivity
 rw [pow_succ (K x b) (n+1)]
 field_simp [hQ,hp] <;>ring
theorem Maxwell_special(a b x:P)(j:I):potential 0 a b x j=VectorExchange.potential a b x j:=by
 unfold potential weight diffV VectorExchange.potential grad
 norm_num;ring
end AdS5CFT4.Protected.Witten.VectorExchange.Mixed
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.sourced_Proca
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.Maxwell_special
