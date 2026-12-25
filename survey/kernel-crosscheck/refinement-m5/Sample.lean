theorem m5sample : True → True :=
  (fun f : True → True => f) (fun h : True => h)
#print axioms m5sample