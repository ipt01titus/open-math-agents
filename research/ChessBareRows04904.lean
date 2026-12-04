import ChessBareBoard

namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem step4904  : Safe .white (position 0x4600000c00000006000006507000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4905  : Safe .white (position 0x4600000c00700006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4906 (h4903 : Safe .white (position 0x4600000c00000006000006500700000000010000 .white)) (h4904 : Safe .white (position 0x4600000c00000006000006507000000000010000 .white)) (h4768 : Safe .white (position 0x4600000c00000006700006500000000000010000 .white)) (h4905 : Safe .white (position 0x4600000c00700006000006500000000000010000 .white)) (h4748 : Safe .white (position 0x4600000c70000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c00000006070006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4600000c00000006000006500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4600000c00000006000006507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4600000c00000006700006500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4600000c00700006000006500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4600000c70000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4903 (.cons h4904 (.cons h4768 (.cons h4905 (.cons h4748 .nil)))))

theorem step4907 (h4906 : Safe .white (position 0x4600000c00000006070006500000000000010000 .black)) : Safe .white (position 0x4600050c00000006070006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c00000006070006500000000000010000 .black)⟩]) (by decide) (.cons h4906 .nil)

theorem step4908 (h4903 : Safe .white (position 0x4600000c00000006000006500700000000010000 .white)) (h4904 : Safe .white (position 0x4600000c00000006000006507000000000010000 .white)) (h4767 : Safe .white (position 0x4600000c00000006070006500000000000010000 .white)) (h4748 : Safe .white (position 0x4600000c70000006000006500000000000010000 .white)) : Safe .white (position 0x4600000c00000006700006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,2),(6,1),none⟩,some (position 0x4600000c00000006000006500700000000010000 .white)⟩, ⟨⟨(7,2),(7,1),none⟩,some (position 0x4600000c00000006000006507000000000010000 .white)⟩, ⟨⟨(7,2),(6,2),none⟩,some (position 0x4600000c00000006070006500000000000010000 .white)⟩, ⟨⟨(7,2),(7,3),none⟩,some (position 0x4600000c70000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4903 (.cons h4904 (.cons h4767 (.cons h4748 .nil))))

theorem step4909 (h4908 : Safe .white (position 0x4600000c00000006700006500000000000010000 .black)) : Safe .white (position 0x4600050c00000006700006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4600000c00000006700006500000000000010000 .black)⟩]) (by decide) (.cons h4908 .nil)

theorem step4910  : Safe .white (position 0x4000000c00700006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4911  : Safe .white (position 0x4000000c70000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4912  : Safe .white (position 0x4070000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4913  : Safe .white (position 0x7000000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4914  : Safe .white (position 0x7000004000000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4915  : Safe .white (position 0x700000004000000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4916 (h4910 : Safe .white (position 0x4000000c00700006000006500000000000010000 .white)) (h4911 : Safe .white (position 0x4000000c70000006000006500000000000010000 .white)) (h4912 : Safe .white (position 0x4070000c00000006000006500000000000010000 .white)) (h4913 : Safe .white (position 0x7000000c00000006000006500000000000010000 .white)) (h4914 : Safe .white (position 0x7000004000000c00000006000006500000000000010000 .white)) (h4915 : Safe .white (position 0x700000004000000c00000006000006500000000000010000 .white)) : Safe .white (position 0x4700000c00000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,4),(5,3),none⟩,some (position 0x4000000c00700006000006500000000000010000 .white)⟩, ⟨⟨(6,4),(7,3),none⟩,some (position 0x4000000c70000006000006500000000000010000 .white)⟩, ⟨⟨(6,4),(5,4),none⟩,some (position 0x4070000c00000006000006500000000000010000 .white)⟩, ⟨⟨(6,4),(7,4),none⟩,some (position 0x7000000c00000006000006500000000000010000 .white)⟩, ⟨⟨(6,4),(5,5),none⟩,some (position 0x7000004000000c00000006000006500000000000010000 .white)⟩, ⟨⟨(6,4),(7,5),none⟩,some (position 0x700000004000000c00000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4910 (.cons h4911 (.cons h4912 (.cons h4913 (.cons h4914 (.cons h4915 .nil))))))

theorem step4917 (h4916 : Safe .white (position 0x4700000c00000006000006500000000000010000 .black)) : Safe .white (position 0x4700050c00000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x4700000c00000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4916 .nil)

theorem step4918  : Safe .white (position 0x600000c07000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4919  : Safe .white (position 0x600000c70000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4920  : Safe .white (position 0x700000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4921  : Safe .white (position 0x70000000600000c00000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4922 (h4918 : Safe .white (position 0x600000c07000006000006500000000000010000 .white)) (h4919 : Safe .white (position 0x600000c70000006000006500000000000010000 .white)) (h4920 : Safe .white (position 0x700000c00000006000006500000000000010000 .white)) (h4921 : Safe .white (position 0x70000000600000c00000006000006500000000000010000 .white)) : Safe .white (position 0x7600000c00000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,4),(6,3),none⟩,some (position 0x600000c07000006000006500000000000010000 .white)⟩, ⟨⟨(7,4),(7,3),none⟩,some (position 0x600000c70000006000006500000000000010000 .white)⟩, ⟨⟨(7,4),(6,4),none⟩,some (position 0x700000c00000006000006500000000000010000 .white)⟩, ⟨⟨(7,4),(6,5),none⟩,some (position 0x70000000600000c00000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4918 (.cons h4919 (.cons h4920 (.cons h4921 .nil))))

theorem step4923 (h4922 : Safe .white (position 0x7600000c00000006000006500000000000010000 .black)) : Safe .white (position 0x7600050c00000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7600000c00000006000006500000000000010000 .black)⟩]) (by decide) (.cons h4922 .nil)

theorem step4924 (h4907 : Safe .white (position 0x4600050c00000006070006000000000000010000 .white)) (h4909 : Safe .white (position 0x4600050c00000006700006000000000000010000 .white)) (h4917 : Safe .white (position 0x4700050c00000006000006000000000000010000 .white)) (h4923 : Safe .white (position 0x7600050c00000006000006000000000000010000 .white)) : Safe .white (position 0x4600050c70000006000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(7,3),(6,2),none⟩,some (position 0x4600050c00000006070006000000000000010000 .white)⟩, ⟨⟨(7,3),(7,2),none⟩,some (position 0x4600050c00000006700006000000000000010000 .white)⟩, ⟨⟨(7,3),(6,4),none⟩,some (position 0x4700050c00000006000006000000000000010000 .white)⟩, ⟨⟨(7,3),(7,4),none⟩,some (position 0x7600050c00000006000006000000000000010000 .white)⟩]) (by decide) (.cons h4907 (.cons h4909 (.cons h4917 (.cons h4923 .nil))))

theorem step4925 (h4924 : Safe .white (position 0x4600050c70000006000006000000000000010000 .black)) : Safe .white (position 0x46000c0c70000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x4600050c70000006000006000000000000010000 .black)⟩]) (by decide) (.cons h4924 .nil)

theorem step4926  : Safe .white (position 0x4600000560000c06000006000700000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4927  : Safe .white (position 0x4600000560000c06000006007000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4928  : Safe .white (position 0x4600000560000c06700006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4929  : Safe .white (position 0x4600000570000c06000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(2,3),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4930 (h4926 : Safe .white (position 0x4600000560000c06000006000700000000010000 .white)) (h4927 : Safe .white (position 0x4600000560000c06000006007000000000010000 .white)) (h4928 : Safe .white (position 0x4600000560000c06700006000000000000010000 .white)) (h4754 : Safe .white (position 0x4600000560700c06000006000000000000010000 .white)) (h4929 : Safe .white (position 0x4600000570000c06000006000000000000010000 .white)) : Safe .white (position 0x4600000560000c06070006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x4600000560000c06000006000700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x4600000560000c06000006007000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x4600000560000c06700006000000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x4600000560700c06000006000000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x4600000570000c06000006000000000000010000 .white)⟩]) (by decide) (.cons h4926 (.cons h4927 (.cons h4928 (.cons h4754 (.cons h4929 .nil)))))

theorem step4931 (h4930 : Safe .white (position 0x4600000560000c06070006000000000000010000 .black)) : Safe .white (position 0x4600000c60000c06070006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x4600000560000c06070006000000000000010000 .black)⟩]) (by decide) (.cons h4930 .nil)

theorem step4932 (h4898 : Safe .white (position 0x46000c0c60000006000006500700000000010000 .white)) (h4900 : Safe .white (position 0x46000c0c60000006000006507000000000010000 .white)) (h4902 : Safe .white (position 0x46000c0c60000006700006500000000000010000 .white)) (h4752 : Safe .white (position 0x46000c0c60700006000006500000000000010000 .white)) (h4925 : Safe .white (position 0x46000c0c70000006000006500000000000010000 .white)) (h4931 : Safe .white (position 0x4600000c60000c06070006500000000000010000 .white)) : Safe .white (position 0x46000c0c60000006070006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(6,2),(6,1),none⟩,some (position 0x46000c0c60000006000006500700000000010000 .white)⟩, ⟨⟨(6,2),(7,1),none⟩,some (position 0x46000c0c60000006000006507000000000010000 .white)⟩, ⟨⟨(6,2),(7,2),none⟩,some (position 0x46000c0c60000006700006500000000000010000 .white)⟩, ⟨⟨(6,2),(5,3),none⟩,some (position 0x46000c0c60700006000006500000000000010000 .white)⟩, ⟨⟨(6,2),(7,3),none⟩,some (position 0x46000c0c70000006000006500000000000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600000c60000c06070006500000000000010000 .white)⟩]) (by decide) (.cons h4898 (.cons h4900 (.cons h4902 (.cons h4752 (.cons h4925 (.cons h4931 .nil))))))

theorem step4933 (h4932 : Safe .white (position 0x46000c0c60000006070006500000000000010000 .black)) : Safe .white (position 0x46000c0c60000006070006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(1,2),none⟩,some (position 0x46000c0c60000006070006500000000000010000 .black)⟩]) (by decide) (.cons h4932 .nil)

theorem step4934  : Safe .white (position 0x4600000c60000506070006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4935  : Safe .white (position 0x4600000c60070506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4936  : Safe .white (position 0x4670000c60000506000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,3),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4937 (h4934 : Safe .white (position 0x4600000c60000506070006000000000000010000 .white)) (h4935 : Safe .white (position 0x4600000c60070506000006000000000000010000 .white)) (h4936 : Safe .white (position 0x4670000c60000506000006000000000000010000 .white)) : Safe .white (position 0x4600000c60700506000006000000000000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(6,2),none⟩,some (position 0x4600000c60000506070006000000000000010000 .white)⟩, ⟨⟨(5,3),(4,3),none⟩,some (position 0x4600000c60070506000006000000000000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x4670000c60000506000006000000000000010000 .white)⟩]) (by decide) (.cons h4934 (.cons h4935 (.cons h4936 .nil)))

theorem step4938 (h4937 : Safe .white (position 0x4600000c60700506000006000000000000010000 .black)) : Safe .white (position 0x4600000c60700c06000006000000500000010000 .white) :=
  node_sound (es := [⟨⟨(3,1),(2,3),none⟩,some (position 0x4600000c60700506000006000000000000010000 .black)⟩]) (by decide) (.cons h4937 .nil)

theorem step4939 (h4758 : Safe .white (position 0x46000c0c60000006000706000000500000010000 .white)) (h4933 : Safe .white (position 0x46000c0c60000006070006000000500000010000 .white)) (h4886 : Safe .white (position 0x46070c0c60000006000006000000500000010000 .white)) (h4890 : Safe .white (position 0x46700c0c60000006000006000000500000010000 .white)) (h4938 : Safe .white (position 0x4600000c60700c06000006000000500000010000 .white)) : Safe .white (position 0x46000c0c60700006000006000000500000010000 .black) :=
  node_sound (es := [⟨⟨(5,3),(4,2),none⟩,some (position 0x46000c0c60000006000706000000500000010000 .white)⟩, ⟨⟨(5,3),(6,2),none⟩,some (position 0x46000c0c60000006070006000000500000010000 .white)⟩, ⟨⟨(5,3),(4,4),none⟩,some (position 0x46070c0c60000006000006000000500000010000 .white)⟩, ⟨⟨(5,3),(5,4),none⟩,some (position 0x46700c0c60000006000006000000500000010000 .white)⟩, ⟨⟨(2,4),(2,3),none⟩,some (position 0x4600000c60700c06000006000000500000010000 .white)⟩]) (by decide) (.cons h4758 (.cons h4933 (.cons h4886 (.cons h4890 (.cons h4938 .nil)))))

theorem step4940 (h4939 : Safe .white (position 0x46000c0c60700006000006000000500000010000 .black)) : Safe .white (position 0x46000c0c60700006005006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(5,2),(3,1),none⟩,some (position 0x46000c0c60700006000006000000500000010000 .black)⟩]) (by decide) (.cons h4939 .nil)

theorem step4941  : Safe .white (position 0x74600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4942  : Safe .white (position 0x7004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4943  : Safe .white (position 0x7000000004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4944  : Safe .white (position 0x70000000004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4945  : Safe .white (position 0x700000000004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4946 (h4941 : Safe .white (position 0x74600000c60000606000000500000000000010000 .white)) (h4942 : Safe .white (position 0x7004600000c60000606000000500000000000010000 .white)) (h4943 : Safe .white (position 0x7000000004600000c60000606000000500000000000010000 .white)) (h4944 : Safe .white (position 0x70000000004600000c60000606000000500000000000010000 .white)) (h4945 : Safe .white (position 0x700000000004600000c60000606000000500000000000010000 .white)) : Safe .white (position 0x704600000c60000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,5),none⟩,some (position 0x74600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x7004600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x7000000004600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x70000000004600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x700000000004600000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4941 (.cons h4942 (.cons h4943 (.cons h4944 (.cons h4945 .nil)))))

theorem step4947 (h4946 : Safe .white (position 0x704600000c60000606000000500000000000010000 .black)) : Safe .white (position 0x704600050c60000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x704600000c60000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4946 .nil)

theorem step4948  : Safe .white (position 0x704600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4949  : Safe .white (position 0x700000000000000004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4950  : Safe .white (position 0x7000000000000000004600000c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4951 (h4941 : Safe .white (position 0x74600000c60000606000000500000000000010000 .white)) (h4948 : Safe .white (position 0x704600000c60000606000000500000000000010000 .white)) (h4944 : Safe .white (position 0x70000000004600000c60000606000000500000000000010000 .white)) (h4949 : Safe .white (position 0x700000000000000004600000c60000606000000500000000000010000 .white)) (h4950 : Safe .white (position 0x7000000000000000004600000c60000606000000500000000000010000 .white)) : Safe .white (position 0x7000000004600000c60000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,6),(0,5),none⟩,some (position 0x74600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,5),none⟩,some (position 0x704600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,6),none⟩,some (position 0x70000000004600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(0,7),none⟩,some (position 0x700000000000000004600000c60000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,7),none⟩,some (position 0x7000000000000000004600000c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4941 (.cons h4948 (.cons h4944 (.cons h4949 (.cons h4950 .nil)))))

theorem step4952 (h4951 : Safe .white (position 0x7000000004600000c60000606000000500000000000010000 .black)) : Safe .white (position 0x7000000004600050c60000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7000000004600000c60000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4951 .nil)

theorem step4953 (h4947 : Safe .white (position 0x704600050c60000606000000000000000000010000 .white)) (h4952 : Safe .white (position 0x7000000004600050c60000606000000000000000000010000 .white)) : Safe .white (position 0x74600050c60000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(1,5),none⟩,some (position 0x704600050c60000606000000000000000000010000 .white)⟩, ⟨⟨(0,5),(0,6),none⟩,some (position 0x7000000004600050c60000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4947 (.cons h4952 .nil))

theorem step4954 (h4953 : Safe .white (position 0x74600050c60000606000000000000000000010000 .black)) : Safe .white (position 0x746000c0c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,some (position 0x74600050c60000606000000000000000000010000 .black)⟩]) (by decide) (.cons h4953 .nil)

theorem step4955  : Safe .white (position 0x746000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4956  : Safe .white (position 0x70046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4957  : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4958  : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4959  : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4960 (h4955 : Safe .white (position 0x746000c0060000606000000500000000000010000 .white)) (h4956 : Safe .white (position 0x70046000c0060000606000000500000000000010000 .white)) (h4957 : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4959 : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x7046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,5),none⟩,some (position 0x746000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x70046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4955 (.cons h4956 (.cons h4957 (.cons h4958 (.cons h4959 .nil)))))

theorem step4961 (h4960 : Safe .white (position 0x7046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x7046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4960 .nil)

theorem step4962  : Safe .white (position 0x500000000046070c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4963  : Safe .white (position 0x500000070046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4964  : Safe .white (position 0x500007000046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4965  : Safe .white (position 0x7500000000046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4966  : Safe .white (position 0x70500000000046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4967  : Safe .white (position 0x700500000000046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4968 (h4962 : Safe .white (position 0x500000000046070c0060000606000000000000000000010000 .white)) (h4963 : Safe .white (position 0x500000070046000c0060000606000000000000000000010000 .white)) (h4964 : Safe .white (position 0x500007000046000c0060000606000000000000000000010000 .white)) (h4965 : Safe .white (position 0x7500000000046000c0060000606000000000000000000010000 .white)) (h4966 : Safe .white (position 0x70500000000046000c0060000606000000000000000000010000 .white)) (h4967 : Safe .white (position 0x700500000000046000c0060000606000000000000000000010000 .white)) : Safe .white (position 0x500000700046000c0060000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,5),(4,4),none⟩,some (position 0x500000000046070c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,5),(2,5),none⟩,some (position 0x500000070046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,5),(4,5),none⟩,some (position 0x500007000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,5),(2,6),none⟩,some (position 0x7500000000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,5),(3,6),none⟩,some (position 0x70500000000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,5),(4,6),none⟩,some (position 0x700500000000046000c0060000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4962 (.cons h4963 (.cons h4964 (.cons h4965 (.cons h4966 (.cons h4967 .nil))))))

theorem step4969 (h4968 : Safe .white (position 0x500000700046000c0060000606000000000000000000010000 .black)) : Safe .white (position 0x700046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x500000700046000c0060000606000000000000000000010000 .black)⟩]) (by decide) (.cons h4968 .nil)

theorem step4970  : Safe .white (position 0x7046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4971  : Safe .white (position 0x700046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4972  : Safe .white (position 0x70000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4973  : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4974  : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4975  : Safe .white (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4976 (h4970 : Safe .white (position 0x7046000c0060000606000000500000000000010000 .white)) (h4956 : Safe .white (position 0x70046000c0060000606000000500000000000010000 .white)) (h4971 : Safe .white (position 0x700046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4972 : Safe .white (position 0x70000000000046000c0060000606000000500000000000010000 .white)) (h4973 : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)) (h4974 : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)) (h4975 : Safe .white (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x70046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4970 (.cons h4956 (.cons h4971 (.cons h4958 (.cons h4972 (.cons h4973 (.cons h4974 (.cons h4975 .nil))))))))

theorem step4977 (h4976 : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x7000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4976 .nil)

theorem step4978  : Safe .white (position 0x7000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4979  : Safe .white (position 0x700000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4980 (h4956 : Safe .white (position 0x70046000c0060000606000000500000000000010000 .white)) (h4971 : Safe .white (position 0x700046000c0060000606000000500000000000010000 .white)) (h4978 : Safe .white (position 0x7000046000c0060000606000000500000000000010000 .white)) (h4959 : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .white)) (h4979 : Safe .white (position 0x700000000000046000c0060000606000000500000000000010000 .white)) (h4974 : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)) (h4975 : Safe .white (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x70000000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,6),(2,5),none⟩,some (position 0x70046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(3,5),none⟩,some (position 0x700046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(4,5),none⟩,some (position 0x7000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(2,6),none⟩,some (position 0x7000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(4,6),none⟩,some (position 0x700000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(2,7),none⟩,some (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(3,6),(3,7),none⟩,some (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4956 (.cons h4971 (.cons h4978 (.cons h4959 (.cons h4979 (.cons h4974 (.cons h4975 .nil)))))))

theorem step4981 (h4980 : Safe .white (position 0x70000000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x70000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4980 .nil)

theorem step4982 (h4961 : Safe .white (position 0x7046000c0560000606000000000000000000010000 .white)) (h4969 : Safe .white (position 0x700046000c0560000606000000000000000000010000 .white)) (h4977 : Safe .white (position 0x7000000000046000c0560000606000000000000000000010000 .white)) (h4981 : Safe .white (position 0x70000000000046000c0560000606000000000000000000010000 .white)) : Safe .white (position 0x70046000c0560000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(1,5),none⟩,some (position 0x7046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x700046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x7000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x70000000000046000c0560000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4961 (.cons h4969 (.cons h4977 (.cons h4981 .nil))))

theorem step4983 (h4982 : Safe .white (position 0x70046000c0560000606000000000000000000010000 .black)) : Safe .white (position 0x70046000c0c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x70046000c0560000606000000000000000000010000 .black)⟩]) (by decide) (.cons h4982 .nil)

theorem step4984 (h4970 : Safe .white (position 0x7046000c0060000606000000500000000000010000 .white)) (h4957 : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x746000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,5),(1,5),none⟩,some (position 0x7046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,5),(0,6),none⟩,some (position 0x70000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,5),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4970 (.cons h4957 (.cons h4958 .nil)))

theorem step4985 (h4984 : Safe .white (position 0x746000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x746000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x746000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4984 .nil)

theorem step4986 (h4957 : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4973 : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x7000000000000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(0,6),none⟩,some (position 0x70000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,7),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,7),(1,7),none⟩,some (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4957 (.cons h4958 (.cons h4973 .nil)))

theorem step4987 (h4986 : Safe .white (position 0x7000000000000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x7000000000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x7000000000000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4986 .nil)

theorem step4988  : Safe .white (position 0x7000000000000000046000c0060000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step4989 (h4957 : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4959 : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .white)) (h4988 : Safe .white (position 0x7000000000000000046000c0060000606000000500000000000010000 .white)) (h4974 : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,7),(0,6),none⟩,some (position 0x70000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,7),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,7),(2,6),none⟩,some (position 0x7000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,7),(0,7),none⟩,some (position 0x7000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(1,7),(2,7),none⟩,some (position 0x700000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4957 (.cons h4958 (.cons h4959 (.cons h4988 (.cons h4974 .nil)))))

theorem step4990 (h4989 : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x70000000000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000000000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4989 .nil)

theorem step4991 (h4985 : Safe .white (position 0x746000c0560000606000000000000000000010000 .white)) (h4961 : Safe .white (position 0x7046000c0560000606000000000000000000010000 .white)) (h4987 : Safe .white (position 0x7000000000000000046000c0560000606000000000000000000010000 .white)) (h4990 : Safe .white (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)) : Safe .white (position 0x70000000046000c0560000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,6),(0,5),none⟩,some (position 0x746000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(0,6),(1,5),none⟩,some (position 0x7046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(0,6),(0,7),none⟩,some (position 0x7000000000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(0,6),(1,7),none⟩,some (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4985 (.cons h4961 (.cons h4987 (.cons h4990 .nil))))

theorem step4992 (h4991 : Safe .white (position 0x70000000046000c0560000606000000000000000000010000 .black)) : Safe .white (position 0x70000000046000c0c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x70000000046000c0560000606000000000000000000010000 .black)⟩]) (by decide) (.cons h4991 .nil)

theorem step4993 (h4955 : Safe .white (position 0x746000c0060000606000000500000000000010000 .white)) (h4970 : Safe .white (position 0x7046000c0060000606000000500000000000010000 .white)) (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4988 : Safe .white (position 0x7000000000000000046000c0060000606000000500000000000010000 .white)) (h4973 : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,6),(0,5),none⟩,some (position 0x746000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,5),none⟩,some (position 0x7046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(0,7),none⟩,some (position 0x7000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(0,6),(1,7),none⟩,some (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4955 (.cons h4970 (.cons h4958 (.cons h4988 (.cons h4973 .nil)))))

theorem step4994 (h4993 : Safe .white (position 0x70000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x70000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x70000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4993 .nil)

theorem step4995 (h4958 : Safe .white (position 0x700000000046000c0060000606000000500000000000010000 .white)) (h4959 : Safe .white (position 0x7000000000046000c0060000606000000500000000000010000 .white)) (h4972 : Safe .white (position 0x70000000000046000c0060000606000000500000000000010000 .white)) (h4973 : Safe .white (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)) (h4975 : Safe .white (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)) : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,7),(1,6),none⟩,some (position 0x700000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,7),(2,6),none⟩,some (position 0x7000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,7),(3,6),none⟩,some (position 0x70000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,7),(1,7),none⟩,some (position 0x70000000000000000046000c0060000606000000500000000000010000 .white)⟩, ⟨⟨(2,7),(3,7),none⟩,some (position 0x7000000000000000000046000c0060000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4958 (.cons h4959 (.cons h4972 (.cons h4973 (.cons h4975 .nil)))))

theorem step4996 (h4995 : Safe .white (position 0x700000000000000000046000c0060000606000000500000000000010000 .black)) : Safe .white (position 0x700000000000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,2),none⟩,some (position 0x700000000000000000046000c0060000606000000500000000000010000 .black)⟩]) (by decide) (.cons h4995 .nil)

theorem step4997 (h4985 : Safe .white (position 0x746000c0560000606000000000000000000010000 .white)) (h4961 : Safe .white (position 0x7046000c0560000606000000000000000000010000 .white)) (h4994 : Safe .white (position 0x70000000046000c0560000606000000000000000000010000 .white)) (h4977 : Safe .white (position 0x7000000000046000c0560000606000000000000000000010000 .white)) (h4987 : Safe .white (position 0x7000000000000000046000c0560000606000000000000000000010000 .white)) (h4990 : Safe .white (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)) (h4996 : Safe .white (position 0x700000000000000000046000c0560000606000000000000000000010000 .white)) : Safe .white (position 0x700000000046000c0560000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,6),(0,5),none⟩,some (position 0x746000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(1,5),none⟩,some (position 0x7046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(0,6),none⟩,some (position 0x70000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(2,6),none⟩,some (position 0x7000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(0,7),none⟩,some (position 0x7000000000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(1,7),none⟩,some (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(1,6),(2,7),none⟩,some (position 0x700000000000000000046000c0560000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4985 (.cons h4961 (.cons h4994 (.cons h4977 (.cons h4987 (.cons h4990 (.cons h4996 .nil)))))))

theorem step4998 (h4997 : Safe .white (position 0x700000000046000c0560000606000000000000000000010000 .black)) : Safe .white (position 0x700000000046000c0c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x700000000046000c0560000606000000000000000000010000 .black)⟩]) (by decide) (.cons h4997 .nil)

theorem step4999  : Safe .white (position 0x700000000500000000046000c0060000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,6),(2,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5000 (h4965 : Safe .white (position 0x7500000000046000c0060000606000000000000000000010000 .white)) (h4966 : Safe .white (position 0x70500000000046000c0060000606000000000000000000010000 .white)) (h4967 : Safe .white (position 0x700500000000046000c0060000606000000000000000000010000 .white)) (h4999 : Safe .white (position 0x700000000500000000046000c0060000606000000000000000000010000 .white)) : Safe .white (position 0x7000000000500000000046000c0060000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(3,7),(2,6),none⟩,some (position 0x7500000000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,7),(3,6),none⟩,some (position 0x70500000000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,7),(4,6),none⟩,some (position 0x700500000000046000c0060000606000000000000000000010000 .white)⟩, ⟨⟨(3,7),(2,7),none⟩,some (position 0x700000000500000000046000c0060000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4965 (.cons h4966 (.cons h4967 (.cons h4999 .nil))))

theorem step5001 (h5000 : Safe .white (position 0x7000000000500000000046000c0060000606000000000000000000010000 .black)) : Safe .white (position 0x7000000000000000000046000c0560000606000000000000000000010000 .white) :=
  node_sound (es := [⟨⟨(0,4),(1,6),none⟩,some (position 0x7000000000500000000046000c0060000606000000000000000000010000 .black)⟩]) (by decide) (.cons h5000 .nil)

theorem step5002 (h4961 : Safe .white (position 0x7046000c0560000606000000000000000000010000 .white)) (h4969 : Safe .white (position 0x700046000c0560000606000000000000000000010000 .white)) (h4981 : Safe .white (position 0x70000000000046000c0560000606000000000000000000010000 .white)) (h4990 : Safe .white (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)) (h4996 : Safe .white (position 0x700000000000000000046000c0560000606000000000000000000010000 .white)) (h5001 : Safe .white (position 0x7000000000000000000046000c0560000606000000000000000000010000 .white)) : Safe .white (position 0x7000000000046000c0560000606000000000000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x7046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x700046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x70000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x70000000000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x700000000000000000046000c0560000606000000000000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x7000000000000000000046000c0560000606000000000000000000010000 .white)⟩]) (by decide) (.cons h4961 (.cons h4969 (.cons h4981 (.cons h4990 (.cons h4996 (.cons h5001 .nil))))))

theorem step5003 (h5002 : Safe .white (position 0x7000000000046000c0560000606000000000000000000010000 .black)) : Safe .white (position 0x7000000000046000c0c60000606000000500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,some (position 0x7000000000046000c0560000606000000000000000000010000 .black)⟩]) (by decide) (.cons h5002 .nil)

theorem step5004 (h4954 : Safe .white (position 0x746000c0c60000606000000500000000000010000 .white)) (h4983 : Safe .white (position 0x70046000c0c60000606000000500000000000010000 .white)) (h4992 : Safe .white (position 0x70000000046000c0c60000606000000500000000000010000 .white)) (h4998 : Safe .white (position 0x700000000046000c0c60000606000000500000000000010000 .white)) (h5003 : Safe .white (position 0x7000000000046000c0c60000606000000500000000000010000 .white)) : Safe .white (position 0x7046000c0c60000606000000500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,5),none⟩,some (position 0x746000c0c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x70046000c0c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x70000000046000c0c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x700000000046000c0c60000606000000500000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x7000000000046000c0c60000606000000500000000000010000 .white)⟩]) (by decide) (.cons h4954 (.cons h4983 (.cons h4992 (.cons h4998 (.cons h5003 .nil)))))

theorem step5005 (h5004 : Safe .white (position 0x7046000c0c60000606000000500000000000010000 .black)) : Safe .white (position 0x7046000c0c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,2),(2,3),none⟩,some (position 0x7046000c0c60000606000000500000000000010000 .black)⟩]) (by decide) (.cons h5004 .nil)

theorem step5006  : Safe .white (position 0x74600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5007  : Safe .white (position 0x7000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5008  : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5009  : Safe .white (position 0x700000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5010 (h5006 : Safe .white (position 0x74600000c60000006000006500000000000010000 .white)) (h4716 : Safe .white (position 0x7004600000c60000006000006500000000000010000 .white)) (h5007 : Safe .white (position 0x7000000004600000c60000006000006500000000000010000 .white)) (h5008 : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white)) (h5009 : Safe .white (position 0x700000000004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x704600000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(1,5),(0,5),none⟩,some (position 0x74600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(2,5),none⟩,some (position 0x7004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(0,6),none⟩,some (position 0x7000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(1,6),none⟩,some (position 0x70000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(1,5),(2,6),none⟩,some (position 0x700000000004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h5006 (.cons h4716 (.cons h5007 (.cons h5008 (.cons h5009 .nil)))))

theorem step5011 (h5010 : Safe .white (position 0x704600000c60000006000006500000000000010000 .black)) : Safe .white (position 0x704600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x704600000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h5010 .nil)

theorem step5012  : Safe .white (position 0x704600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5013 (h4721 : Safe .white (position 0x4600700c60000006000006500000000000010000 .white)) (h5012 : Safe .white (position 0x704600000c60000006000006500000000000010000 .white)) (h4717 : Safe .white (position 0x70004600000c60000006000006500000000000010000 .white)) (h5008 : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white)) (h5009 : Safe .white (position 0x700000000004600000c60000006000006500000000000010000 .white)) (h4861 : Safe .white (position 0x7000000000004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x7004600000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,5),(3,4),none⟩,some (position 0x4600700c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(1,5),none⟩,some (position 0x704600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(3,5),none⟩,some (position 0x70004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(1,6),none⟩,some (position 0x70000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(2,6),none⟩,some (position 0x700000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,5),(3,6),none⟩,some (position 0x7000000000004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h4721 (.cons h5012 (.cons h4717 (.cons h5008 (.cons h5009 (.cons h4861 .nil))))))

theorem step5014 (h5013 : Safe .white (position 0x7004600000c60000006000006500000000000010000 .black)) : Safe .white (position 0x7004600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7004600000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h5013 .nil)

theorem step5015  : Safe .white (position 0x700000000000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5016  : Safe .white (position 0x7000000000000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5017 (h5006 : Safe .white (position 0x74600000c60000006000006500000000000010000 .white)) (h5012 : Safe .white (position 0x704600000c60000006000006500000000000010000 .white)) (h5008 : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white)) (h5015 : Safe .white (position 0x700000000000000004600000c60000006000006500000000000010000 .white)) (h5016 : Safe .white (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x7000000004600000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,6),(0,5),none⟩,some (position 0x74600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,6),(1,5),none⟩,some (position 0x704600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,6),(1,6),none⟩,some (position 0x70000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,6),(0,7),none⟩,some (position 0x700000000000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,6),(1,7),none⟩,some (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h5006 (.cons h5012 (.cons h5008 (.cons h5015 (.cons h5016 .nil)))))

theorem step5018 (h5017 : Safe .white (position 0x7000000004600000c60000006000006500000000000010000 .black)) : Safe .white (position 0x7000000004600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x7000000004600000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h5017 .nil)

theorem step5019  : Safe .white (position 0x70000000000000000004600000c60000006000006500000000000010000 .white) :=
  node_sound (es := [⟨⟨(1,2),(0,4),none⟩,none⟩]) (by decide) (.cons trivial .nil)

theorem step5020 (h5012 : Safe .white (position 0x704600000c60000006000006500000000000010000 .white)) (h4716 : Safe .white (position 0x7004600000c60000006000006500000000000010000 .white)) (h4717 : Safe .white (position 0x70004600000c60000006000006500000000000010000 .white)) (h5008 : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white)) (h4861 : Safe .white (position 0x7000000000004600000c60000006000006500000000000010000 .white)) (h5016 : Safe .white (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)) (h5019 : Safe .white (position 0x70000000000000000004600000c60000006000006500000000000010000 .white)) (h4862 : Safe .white (position 0x700000000000000000004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x700000000004600000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(2,6),(1,5),none⟩,some (position 0x704600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(2,5),none⟩,some (position 0x7004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,5),none⟩,some (position 0x70004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(1,6),none⟩,some (position 0x70000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,6),none⟩,some (position 0x7000000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(1,7),none⟩,some (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(2,7),none⟩,some (position 0x70000000000000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(2,6),(3,7),none⟩,some (position 0x700000000000000000004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h5012 (.cons h4716 (.cons h4717 (.cons h5008 (.cons h4861 (.cons h5016 (.cons h5019 (.cons h4862 .nil))))))))

theorem step5021 (h5020 : Safe .white (position 0x700000000004600000c60000006000006500000000000010000 .black)) : Safe .white (position 0x700000000004600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x700000000004600000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h5020 .nil)

theorem step5022 (h5007 : Safe .white (position 0x7000000004600000c60000006000006500000000000010000 .white)) (h5008 : Safe .white (position 0x70000000004600000c60000006000006500000000000010000 .white)) (h5016 : Safe .white (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)) : Safe .white (position 0x700000000000000004600000c60000006000006500000000000010000 .black) :=
  node_sound (es := [⟨⟨(0,7),(0,6),none⟩,some (position 0x7000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,7),(1,6),none⟩,some (position 0x70000000004600000c60000006000006500000000000010000 .white)⟩, ⟨⟨(0,7),(1,7),none⟩,some (position 0x7000000000000000004600000c60000006000006500000000000010000 .white)⟩]) (by decide) (.cons h5007 (.cons h5008 (.cons h5016 .nil)))

theorem step5023 (h5022 : Safe .white (position 0x700000000000000004600000c60000006000006500000000000010000 .black)) : Safe .white (position 0x700000000000000004600050c60000006000006000000000000010000 .white) :=
  node_sound (es := [⟨⟨(2,4),(1,2),none⟩,some (position 0x700000000000000004600000c60000006000006500000000000010000 .black)⟩]) (by decide) (.cons h5022 .nil)

end ChessBareStrategy
