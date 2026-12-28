import AdS5CFT4.Perturbative.TorusGreenQuarticAMGM
noncomputable section
namespace AdS5CFT4.Perturbative.TorusQuartic
open Finset
theorem quartet_reindex{G:Type*}[AddCommGroup G][DecidableEq G](a:G→ℝ)(s:Finset G):
    (∑ p∈s.product s,∑ q∈s.product s,
        if p.1+p.2=q.1+q.2 then a p.1*a p.2*a q.1*a q.2 else 0)=
      ∑ z∈quartet s,quadProduct a z:=by
  unfold quartet
  rw [sum_filter]
  simp only [quadProduct]
  calc
    _=(∑ p∈s,∑ q∈s,∑ r∈s,∑ t∈s,
        if p+q=r+t then a p*a q*a r*a t else 0):=by
      calc
        _=(∑ p∈s,∑ q∈s,∑ r∈s.product s,
          if p+q=r.1+r.2 then a p*a q*a r.1*a r.2 else 0):=Finset.sum_product s s _
        _=_:=by
          apply sum_congr rfl
          intro p hp
          apply sum_congr rfl
          intro q hq
          exact Finset.sum_product s s _
    _=_:=by
      symm
      calc
        _=(∑ p∈s,∑ q∈s.product (s.product s),
          if p+q.1=q.2.1+q.2.2 then a p*a q.1*a q.2.1*a q.2.2 else 0):=Finset.sum_product s _ _
        _=_:=by
          apply sum_congr rfl
          intro p hp
          calc
            _=(∑ q∈s,∑ r∈s.product s,
              if p+q=r.1+r.2 then a p*a q*a r.1*a r.2 else 0):=Finset.sum_product s _ _
            _=_:=by
              apply sum_congr rfl
              intro q hq
              exact Finset.sum_product s s _

#print axioms quartet_reindex
end AdS5CFT4.Perturbative.TorusQuartic
